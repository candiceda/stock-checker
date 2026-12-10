#!/usr/bin/env python3
"""
NeeDoh stock watcher.

Checks UK shops listed in stores.json and sends a phone alert (via the free
ntfy app) the moment a NeeDoh goes from "sold out" to "in stock".

Uses only the Python standard library, so there is nothing to install.

Environment variables:
  NTFY_TOPIC   required to send alerts (your private ntfy topic name)
  NTFY_SERVER  optional, defaults to https://ntfy.sh
  TEST_ALERT   set to "1" to send a single test notification and exit
  DRY_RUN      set to "1" to print alerts instead of sending them
"""

import json
import os
import re
import sys
import html as html_lib
import time
from concurrent.futures import ThreadPoolExecutor
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
STORES_FILE = HERE / "stores.json"
STATE_FILE = HERE / "state.json"

UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
      "(KHTML, like Gecko) Chrome/130.0 Safari/537.36")

# After this many failed checks in a row for one shop, send one heads-up.
FAIL_ALERT_HOURS = 3  # only warn about a shop after it has failed non-stop for this long
FAIL_ALERT_COOLDOWN_HOURS = 24  # and at most once a day per shop
PAGE_SHOP_EVERY_MINUTES = 10  # shops checked page-by-page are checked less often, to stay polite
FULL_SCAN_EVERY = 30 * 60  # seconds between whole-shop searches for new NeeDoh
RUN_BUDGET = 9 * 60  # stop starting new work after this, so results always get saved
PARALLEL_SHOPS = 10  # shops checked at the same time
REARM_SECONDS = 0  # repeat guard OFF. Set e.g. 3 * 60 to ignore a product that sells out and comes straight back within 3 minutes
NTFY_DEDUPE_MINUTES = 0  # repeat guard OFF. Set e.g. 5 to skip an alert identical to one sent to the phone topic in the last 5 minutes
LISTING_ALERT_WINDOW = 0  # repeat guard OFF. Set e.g. 24 * 3600 to announce the same "new listing" (shop + title) at most once a day
NEWSTOCK_ALERT_WINDOW = 0  # repeat guard OFF. Set e.g. 10 * 60 to announce the same "new & in stock" (shop + title) at most once per 10 minutes
STALE_STATE_HOURS = 6  # if saved state is older than this, catch up silently once instead of replaying old changes
NOTIFY_ATTEMPTS = 3  # tries per phone alert before giving up until the next check


# --------------------------------------------------------------------------
# helpers
# --------------------------------------------------------------------------

def log(msg):
    print(f"[{datetime.now(timezone.utc):%H:%M:%S}] {msg}", flush=True)


def http_get(url, accept="application/json,text/html;q=0.9,*/*;q=0.8", timeout=20):
    req = urllib.request.Request(url, headers={
        "User-Agent": UA,
        "Accept": accept,
        "Accept-Language": "en-GB,en;q=0.9",
    })
    for attempt in (1, 2):
        try:
            with urllib.request.urlopen(req, timeout=timeout) as r:
                return r.read().decode("utf-8", errors="replace")
        except urllib.error.HTTPError as e:
            if attempt == 2 or e.code not in (429, 500, 502, 503, 504):
                raise
        except (urllib.error.URLError, TimeoutError, ConnectionError):
            if attempt == 2:
                raise
        time.sleep(3)  # brief hiccup: wait and try once more


def matches(text, keywords):
    """
    A keyword matches if it appears in the text.
    "gump+tree" means both words must appear (any order).
    "re:..." is a pattern, for names shops spell many ways.
    """
    t = (text or "").lower().replace("-", " ")
    for k in keywords:
        if k.startswith("re:"):
            if re.search(k[3:], t, re.I):
                return True
            continue
        parts = [w.strip().replace("-", " ") for w in k.lower().split("+")]
        if all(w and w in t for w in parts):
            return True
    return False


def load_json(path, default):
    try:
        return json.loads(path.read_text())
    except (FileNotFoundError, json.JSONDecodeError):
        return default


def _announced_key(kind, shop, title):
    return f"{kind}|{shop}|" + " ".join((title or "").split()).lower()


def save_state(state):
    # write to a temp file first so a crash mid-write can't leave a half-written state.json
    # only refresh this stamp every 20 minutes, so quiet checks don't change state.json (and don't make a commit each time)
    if time.time() - state.get("saved_at", 0) > 20 * 60:
        state["saved_at"] = time.time()
    tmp = STATE_FILE.with_suffix(".tmp")
    tmp.write_text(json.dumps(state, indent=1, sort_keys=True, ensure_ascii=False) + "\n")
    tmp.replace(STATE_FILE)


# --------------------------------------------------------------------------
# shop checkers - each returns {product_key: {"title", "url", "available", "price"}}
# --------------------------------------------------------------------------

def _shopify_item(store, base, p, from_js=False):
    variants = p.get("variants", [])
    if from_js:  # /products/<handle>.js gives prices in pence
        available = bool(p.get("available"))
        prices = [v["price"] / 100 for v in variants if isinstance(v.get("price"), (int, float))]
    else:
        available = any(v.get("available") for v in variants)
        prices = [float(v["price"]) for v in variants if v.get("price")]
    item = {
        "title": p.get("title", p["handle"]),
        "url": f"{base}/products/{p['handle']}",
        "available": available,
        "price": f"£{min(prices):.2f}" if prices else "",
    }
    # Shopify "cart link": opens checkout with this item already in the basket
    buyable = [v for v in variants if v.get("available") and v.get("id")]
    if buyable:
        item["checkout"] = f"{base}/cart/{buyable[0]['id']}:1"
    # which colours/options are buyable, so a restock of another colour is also spotted
    item["options"] = {str(v["id"]): str(v.get("title") or "") for v in buyable}
    return item


def _is_needoh(p, keywords, exclude=()):
    # title or brand only - shop tags often mention NeeDoh on lookalike squishies
    if exclude and any(re.search(x, p.get("title", ""), re.I) for x in exclude):
        return False
    return matches(f"{p.get('title', '')} {p.get('vendor', '')}", keywords)


class OutOfTime(Exception):
    pass


def _check_time():
    if time.time() > DEADLINE[0]:
        raise OutOfTime("ran out of time this run, will finish next run")


DEADLINE = [float("inf")]


def _scan_shopify(src, max_pages):
    for page in range(1, max_pages + 1):
        _check_time()
        products = json.loads(http_get(f"{src}?limit=250&page={page}")).get("products", [])
        yield from products
        if len(products) < 250:
            return
        time.sleep(0.5)


def check_shopify(store, keywords, ctx):
    """
    Shopify shops publish their catalogue as JSON.
    - The shop's NeeDoh collection (if it has one) is checked every run.
    - The WHOLE shop is searched for NeeDoh every ~30 minutes, so brand-new
      uploads are found even if the shop never puts them in its NeeDoh section
      (and shops with no NeeDoh yet are still watched).
    - NeeDoh found outside the collection is re-checked every run after that.
    """
    base = store["url"].rstrip("/")
    name = store["name"]
    extras = ctx["state"].setdefault("extras", {})
    found = {}

    in_collection = set()
    for handle in store.get("collections", []):
        for p in _scan_shopify(f"{base}/collections/{handle}/products.json", store.get("max_pages", 4)):
            if _is_needoh(p, keywords, store.get("exclude", [])):
                found[f"{name}|{p['handle']}"] = _shopify_item(store, base, p)
                in_collection.add(p["handle"])

    fast = ctx.get("fast", False)
    full_scan = not fast and (ctx["full_scan"] or name not in extras)
    if full_scan:
        outside = []
        for p in _scan_shopify(f"{base}/products.json", store.get("full_scan_pages", 40)):
            if _is_needoh(p, keywords, store.get("exclude", [])) and p["handle"] not in in_collection:
                found[f"{name}|{p['handle']}"] = _shopify_item(store, base, p)
                outside.append(p["handle"])
        extras[name] = sorted(outside)
    else:
        # Shopify lists the newest uploads first, so one quick look at page 1
        # every run catches brand-new products within minutes, not 30.
        known = set(extras.get(name, []))
        for p in _scan_shopify(f"{base}/products.json", 1):
            if _is_needoh(p, keywords, store.get("exclude", [])) and p["handle"] not in in_collection:
                found[f"{name}|{p['handle']}"] = _shopify_item(store, base, p)
                if p["handle"] not in known:
                    extras.setdefault(name, []).append(p["handle"])
                    known.add(p["handle"])
        for handle in ([] if fast else extras.get(name, [])):
            if f"{name}|{handle}" in found:
                continue
            try:
                p = json.loads(http_get(f"{base}/products/{handle}.js"))
                found[f"{name}|{handle}"] = _shopify_item(store, base, p, from_js=True)
            except urllib.error.HTTPError as e:
                if e.code != 404:  # 404 = product removed, just drop it
                    raise
            time.sleep(0.5)
    return found


LD_RE = re.compile(r'<script[^>]+application/ld\+json[^>]*>(.*?)</script>', re.S | re.I)


def _walk_ld(node):
    # visit every nested object (shops spell keys differently, e.g. "Offers" vs "offers")
    if isinstance(node, list):
        for n in node:
            yield from _walk_ld(n)
    elif isinstance(node, dict):
        yield node
        for value in node.values():
            if isinstance(value, (dict, list)):
                yield from _walk_ld(value)


META_AVAIL_RE = re.compile(
    r'<meta[^>]+(?:property|name)=["\'](?:og:availability|product:availability)["\'][^>]*'
    r'content=["\']([^"\']+)["\']', re.I)
META_AVAIL_RE2 = re.compile(  # same tag with the attributes the other way round
    r'<meta[^>]+content=["\']([^"\']+)["\'][^>]*'
    r'(?:property|name)=["\'](?:og:availability|product:availability)["\']', re.I)


def _read_product_page(store, url):
    html = http_get(url, accept="text/html,*/*;q=0.8")
    title, available, price = None, None, ""

    # 1) shop-specific markers, when given (most precise)
    oos_pat = store.get("out_of_stock_pattern") or (re.escape(store["out_of_stock_text"])
                                                     if store.get("out_of_stock_text") else None)
    in_pat = store.get("in_stock_pattern")
    if oos_pat or in_pat:
        if oos_pat and re.search(oos_pat, html, re.I):
            available = False
        elif in_pat and re.search(in_pat, html, re.I):
            available = True
        else:
            # neither marker: probably a block page or the shop changed its site
            raise RuntimeError("stock markers not found")

    # 2) schema.org data (what Google reads)
    ld_available = None
    for block in LD_RE.findall(html):
        try:
            data = json.loads(block.strip())
        except json.JSONDecodeError:
            continue
        for node in _walk_ld(data):
            typ = str(node.get("@type", ""))
            if "Product" in typ and node.get("name") and not title:
                title = html_lib.unescape(str(node["name"]))
            if "availability" in node:
                is_in = "instock" in str(node["availability"]).lower().replace("_", "")
                ld_available = bool(ld_available) or is_in
                if node.get("price") and not price:
                    price = f"£{node['price']}"
    if available is None:
        available = ld_available

    # 3) social-media meta tags (e.g. Urban Outfitters)
    if available is None:
        m = META_AVAIL_RE.search(html) or META_AVAIL_RE2.search(html)
        if m:
            v = m.group(1).lower().replace(" ", "").replace("_", "")
            available = v in ("instock", "in", "available")

    if available is None:
        raise RuntimeError("no stock info on page")
    if not title:
        m = re.search(r"<title>(.*?)</title>", html, re.S | re.I)
        title = html_lib.unescape(m.group(1).strip()) if m else url
    return {"title": title, "url": url, "available": available, "price": price}


HREF_RE = re.compile(r'<a\b[^>]*?href=["\']([^"\'#]+)["\'][^>]*>(.{0,400}?)</a>', re.S | re.I)
TAG_RE = re.compile(r"<[^>]+>")


def _discover(store, keywords):
    """Read the shop's own NeeDoh search/brand page and pick out product links."""
    found, errors = [], []
    pages = store.get("discover", [])
    for d in pages:
        try:
            page = http_get(d["url"], accept="text/html,*/*;q=0.8")
        except Exception as e:  # noqa: BLE001 - one bad search page shouldn't stop the others
            errors.append(e)
            continue
        for href, inner in HREF_RE.findall(page):
            url = urllib.parse.urljoin(d["url"], html_lib.unescape(href)).split("?")[0]
            if not re.search(d["link_pattern"], url, re.I):
                continue
            text = html_lib.unescape(TAG_RE.sub(" ", inner))
            if matches(url.replace("-", " "), keywords) or matches(url, keywords) or matches(text, keywords):
                found.append(url)
        time.sleep(1)
    if pages and len(errors) == len(pages):
        raise errors[0]
    return found


def check_product_pages(store, keywords, ctx):
    """
    Any shop: read each NeeDoh product page.
    If the shop has a search/brand page ("discover"), it's read every run so
    newly uploaded NeeDoh pages are added automatically.
    One bad page doesn't stop the rest.
    """
    known = ctx["state"].setdefault("discovered", {}).setdefault(store["name"], [])
    discover_error = None
    try:
        for url in _discover(store, keywords):
            if url not in known and url not in store.get("products", []):
                known.append(url)
                log(f"{store['name']}: found new NeeDoh page {url}")
    except Exception as e:  # noqa: BLE001
        discover_error = e
        log(f"{store['name']}: couldn't read search page: {e}")

    found, errors = {}, []
    urls = list(dict.fromkeys(store.get("products", []) + known))
    for url in urls:
        if time.time() > DEADLINE[0]:
            break  # out of time: report what we have, the rest is checked next run
        try:
            found[f"{store['name']}|{url}"] = _read_product_page(store, url)
        except Exception as e:  # noqa: BLE001
            errors.append(f"{url.rstrip('/').rsplit('/', 1)[-1]}: {e}")
        time.sleep(1)
    if errors:
        log(f"{store['name']}: skipped {len(errors)} page(s): {'; '.join(errors)[:300]}")
    if urls and not found:
        raise RuntimeError(f"all {len(urls)} pages failed ({errors[0]})")
    if not urls and discover_error:
        raise discover_error
    return found


def check_woocommerce(store, keywords, ctx):
    """WooCommerce (WordPress) shops have a public Store API with stock info."""
    base = store["url"].rstrip("/")
    found = {}
    for term in store.get("search_terms", ["needoh", "nee doh", "gump", "scrunchems", "squish flow"]):
        q = urllib.parse.quote(term)
        data = json.loads(http_get(f"{base}/wp-json/wc/store/v1/products?search={q}&per_page=100"))
        for p in data:
            name = html_lib.unescape(p.get("name", ""))
            if not matches(name, keywords):
                continue
            prices = p.get("prices") or {}
            price = ""
            if prices.get("price"):
                minor = int(prices.get("currency_minor_unit", 2))
                price = f"£{int(prices['price']) / 10 ** minor:.2f}"
            found[f"{store['name']}|{p['id']}"] = {
                "title": name,
                "url": p.get("permalink", base),
                "available": bool(p.get("is_in_stock")),
                "price": price,
            }
        time.sleep(1)
    return found


CHECKERS = {"shopify": check_shopify, "product_pages": check_product_pages,
            "woocommerce": check_woocommerce}


# --------------------------------------------------------------------------
# alerts
# --------------------------------------------------------------------------

def _ascii_url(url):
    # HTTP headers must be latin-1/ASCII; percent-encode anything else in a link
    return urllib.parse.quote(url, safe=":/?&=%#@+,;~!$'()*")


def _already_sent(server, topic, title, message, minutes):
    """Ask ntfy what was recently sent to this topic. This works even if the saved state was lost,
    because ntfy itself remembers. If ntfy can't be asked, return False (better a repeat than a miss)."""
    try:
        text = http_get(f"{server}/{topic}/json?poll=1&since={int(minutes)}m", accept="*/*", timeout=10)
        for line in text.splitlines():
            try:
                m = json.loads(line)
            except json.JSONDecodeError:
                continue
            if (m.get("event") == "message" and (m.get("title") or "") == title
                    and (m.get("message") or "").strip() == message.strip()):
                return True
    except Exception as e:  # noqa: BLE001
        log(f"Couldn't check recent alerts ({e}); sending anyway")
    return False


def notify(title, message, click=None, priority="high", tags="tada", product_url=None, dedupe_minutes=0):
    """Send a phone alert. Returns True if sent (or intentionally not sent), False if it failed.
    Never raises, so one failed alert can't crash the run before state is saved."""
    topic = os.environ.get("NTFY_TOPIC", "").strip()
    server = os.environ.get("NTFY_SERVER", "https://ntfy.sh").rstrip("/")
    if os.environ.get("DRY_RUN") == "1" or not topic:
        log(f"ALERT (not sent{'' if topic else ', no NTFY_TOPIC set'}): {title} | {message} | {click}")
        return True
    title = re.sub(r"[\x00-\x1f\x7f]", " ", title)  # no control characters in a header
    headers = {
        # ntfy headers must be latin-1; the body can be full UTF-8
        "Title": title.encode("latin-1", "replace").decode("latin-1"),
        "Priority": priority,
        "Tags": tags,
    }
    link_headers = {}
    if click:
        click = _ascii_url(click)
        link_headers["Click"] = click
        if product_url and _ascii_url(product_url) != click:
            link_headers["Actions"] = f"view, Checkout now, {click}; view, See product, {_ascii_url(product_url)}"
        else:
            link_headers["Actions"] = f"view, Open shop, {click}"
    if dedupe_minutes and _already_sent(server, topic, headers["Title"], message, dedupe_minutes):
        log(f"Skipped repeat alert (identical one sent in the last {dedupe_minutes} min): {title}")
        return True

    # Try 1: the full alert. If ntfy rejects it (HTTP 400, e.g. an odd character in a link), try 2 sends it
    # with the link written into the message instead of as buttons, and try 3 also simplifies the title,
    # so the alert still reaches you instead of being lost.
    plain_title = title.encode("ascii", "replace").decode("ascii")
    tries = [
        (headers, link_headers, message),
        (headers, {}, message + (f"\n{click}" if click else "")),
        ({**headers, "Title": plain_title}, {}, message.encode("ascii", "replace").decode("ascii")
         + (f"\n{click}" if click else "")),
    ]
    for attempt, (hdrs, links, body) in enumerate(tries[:NOTIFY_ATTEMPTS], 1):
        try:
            req = urllib.request.Request(f"{server}/{topic}", data=body.encode("utf-8"),
                                         headers={**hdrs, **links}, method="POST")
            urllib.request.urlopen(req, timeout=20).read()
            log(f"Alert sent{'' if attempt == 1 else f' (simplified, try {attempt})'}: {title}")
            return True
        except Exception as e:  # noqa: BLE001 - includes ntfy rate limits (429) and timeouts
            reason = ""
            if isinstance(e, urllib.error.HTTPError):
                try:
                    reason = " - " + e.read().decode("utf-8", "replace")[:200]
                except Exception:  # noqa: BLE001
                    pass
            log(f"Alert failed (attempt {attempt}/{NOTIFY_ATTEMPTS}): {title} - {e}{reason}")
            if attempt < NOTIFY_ATTEMPTS and not (isinstance(e, urllib.error.HTTPError) and e.code == 400):
                time.sleep(2 * attempt)
    return False


# --------------------------------------------------------------------------
# main
# --------------------------------------------------------------------------

def main():
    if os.environ.get("TEST_ALERT") == "1":
        notify("NeeDoh watcher is working!",
               "This is a test. You'll get an alert like this when something comes back in stock.",
               click="https://www.bigjigstoys.co.uk/collections/nee-doh",
               priority="urgent", tags="rotating_light,tada")
        return 0

    config = load_json(STORES_FILE, None)
    if not config:
        log("stores.json missing or invalid")
        return 1
    keywords = config.get("keywords", ["needoh", "nee doh", "nee-doh"])
    state = load_json(STATE_FILE, {})
    for k in ("products", "failures", "baselined"):
        state.setdefault(k, {} if k != "baselined" else [])
    first_run = not state["baselined"]
    # If the saved state is very old (e.g. it stopped being saved), replaying every change since then
    # would be a flood of out-of-date alerts. Catch up silently once and send one summary instead.
    catch_up = (not first_run and "--fast" not in sys.argv
                and time.time() - state.get("saved_at", 0) > STALE_STATE_HOURS * 3600)
    if catch_up:
        log("Saved state is old - catching up silently this run, then sending one summary")
    log(f"State loaded: {len(state['products'])} products tracked across {len(state['baselined'])} shops")

    # search every shop's whole catalogue roughly every 30 minutes
    fast = "--fast" in sys.argv  # quick extra look at the busiest shops between full rounds
    slot = int(time.time() // FULL_SCAN_EVERY)
    ctx = {"state": state, "fast": fast,
           "full_scan": not fast and state.get("full_scan_slot") != slot}
    if ctx["full_scan"]:
        log("Full search of every shop this run")
        state["full_scan_slot"] = slot

    in_stock_now, new_shops = [], []
    DEADLINE[0] = time.time() + RUN_BUDGET
    stores = [st for st in config["stores"] if st.get("enabled", True) is not False]
    if fast:
        stores = [st for st in stores if st.get("fast") and st["type"] == "shopify"]

    last_checked = state.setdefault("last_checked", {})

    def every_of(store):
        return store.get("every_minutes",
                         PAGE_SHOP_EVERY_MINUTES if store["type"] == "product_pages" else 0)

    def due(store):
        return time.time() - last_checked.get(store["name"], 0) >= every_of(store) * 60 - 30

    stores = [st for st in stores if due(st)]

    def run_one(store):
        try:
            return CHECKERS[store["type"]](store, store.get("keywords", keywords), ctx), None
        except Exception as e:  # noqa: BLE001
            return None, e

    with ThreadPoolExecutor(max_workers=PARALLEL_SHOPS) as pool:
        outcomes = list(pool.map(run_one, stores))

    for store, (results, err) in zip(stores, outcomes):
        name = store["name"]
        if isinstance(err, OutOfTime):
            log(f"{name}: {err}")
            continue
        if every_of(store):
            last_checked[name] = time.time()  # also on failure, so a blocking shop isn't hammered
        try:
            if err:
                raise err
        except Exception as e:  # noqa: BLE001 - keep going with the other shops
            now = time.time()
            f = state["failures"].get(name)
            if not isinstance(f, dict):
                f = {"since": now, "warned": False}
                state["failures"][name] = f
            hours = (now - f["since"]) / 3600
            log(f"{name}: check failed (failing for {hours:.1f}h): {e}")
            last_warn = state.setdefault("fail_warned_at", {}).get(name, 0)
            if (not f["warned"] and hours >= FAIL_ALERT_HOURS
                    and now - last_warn >= FAIL_ALERT_COOLDOWN_HOURS * 3600):
                f["warned"] = True
                state["fail_warned_at"][name] = now
                notify(f"Can't check {name} right now",
                       f"{name} hasn't been readable for {FAIL_ALERT_HOURS} hours ({e}). "
                       "It may be blocking the checker; all other shops are still being watched. "
                       "You won't be told about this shop again for at least a day.",
                       priority="low", tags="warning")
            continue

        f = state["failures"].get(name)
        if isinstance(f, dict) and f.get("warned"):
            notify(f"{name} is being checked again", "Back to normal.", priority="min", tags="white_check_mark")
        state["failures"].pop(name, None)
        avail = sum(1 for r in results.values() if r["available"])
        log(f"{name}: {len(results)} NeeDoh products, {avail} in stock")

        # the first time we see a shop, just remember what it has (no alert storm)
        new_shop = name not in state["baselined"]
        baseline = new_shop or catch_up
        if new_shop:
            state["baselined"].append(name)
            new_shops.append(name)

        oos_since = state.setdefault("oos_since", {})  # key -> when it sold out (for the flicker guard)
        opt_gone = state.setdefault("opt_gone", {})    # key -> {variant id: when that option sold out}
        # (kind|shop|title) -> when announced. Guards against a shop re-creating a listing under a new
        # web address each time, which would otherwise look like a brand-new product on every check.
        announced = state.setdefault("announced", {})
        for k in [k for k, t in announced.items() if time.time() - t > 2 * 86400]:
            del announced[k]
        for key, item in results.items():
            now = time.time()
            before = state["products"].get(key)
            was_available = before["available"] if before else False
            if item["available"]:
                in_stock_now.append(f"{item['title']} ({name})")
            delivered = None  # None = no alert needed; True/False = alert sent / failed (a failed one is retried)
            if not baseline:
                price = f" - {item['price']}" if item["price"] else ""
                if item["available"] and not was_available:
                    gone_for = now - oos_since[key] if key in oos_since else None
                    akey = _announced_key("stock", name, item["title"])
                    if before is not None and gone_for is not None and gone_for < REARM_SECONDS:
                        # sold out and came straight back: shops' feeds flicker, so don't re-alert
                        log(f"{name}: {item['title']} flickered back after {gone_for:.0f}s - not alerting again")
                    elif before is None and now - announced.get(akey, 0) < NEWSTOCK_ALERT_WINDOW:
                        log(f"{name}: {item['title']} already announced as in stock recently - not alerting again")
                        announced[akey] = now
                    else:
                        label = "NEW & IN STOCK" if before is None else "BACK IN STOCK"
                        checkout = item.get("checkout")
                        tap = "Tap to go straight to checkout." if checkout else "Tap to open the shop."
                        opts = ", ".join(x for x in item.get("options", {}).values() if x and x != "Default Title")
                        delivered = notify(f"{label}: {item['title']}"[:120],
                                           f"{item['title']}{price}\n{('In stock: ' + opts + chr(10)) if opts else ''}"
                                           f"at {name}\n{tap}",
                                           click=checkout or item["url"], product_url=item["url"],
                                           priority="urgent", tags="rotating_light,tada",
                                           dedupe_minutes=NTFY_DEDUPE_MINUTES)
                        if delivered:
                            announced[akey] = now
                elif item["available"] and "options" in before and "options" in item:
                    gone = opt_gone.get(key, {})
                    new_opts = {k: v for k, v in item["options"].items()
                                if k not in before["options"] and now - gone.get(k, 0) >= REARM_SECONDS}
                    if new_opts:
                        vid, label = next(iter(new_opts.items()))
                        names = ", ".join(x for x in new_opts.values() if x and x != "Default Title")
                        base = item["url"].split("/products/")[0]
                        checkout = f"{base}/cart/{vid}:1"
                        delivered = notify(f"MORE IN STOCK: {item['title']}"[:120],
                                           f"{item['title']}{price}\n{('Now also: ' + names + chr(10)) if names else ''}"
                                           f"at {name}\nTap to go straight to checkout.",
                                           click=checkout, product_url=item["url"],
                                           priority="urgent", tags="rotating_light,tada",
                                           dedupe_minutes=NTFY_DEDUPE_MINUTES)
                elif before is None:
                    akey = _announced_key("listing", name, item["title"])
                    if now - announced.get(akey, 0) < LISTING_ALERT_WINDOW:
                        log(f"{name}: {item['title']} already announced as a new listing - not alerting again")
                        announced[akey] = now
                    else:
                        delivered = notify(f"New listing: {item['title']}"[:120],
                                           f"{name} has just added {item['title']}{price}. It's not buyable yet, "
                                           "but you'll get a loud alert the moment it is.",
                                           click=item["url"], priority="default", tags="new",
                                           dedupe_minutes=NTFY_DEDUPE_MINUTES)
                        if delivered:
                            announced[akey] = now
            if delivered is False:
                continue  # keep the old state, so this one alert is retried next check (and nothing else repeats)

            # remember when things sold out, for the flicker guard above
            if before is not None and before["available"] and not item["available"]:
                oos_since[key] = now
            elif item["available"]:
                oos_since.pop(key, None)
            gone = opt_gone.setdefault(key, {})
            for vid in (before or {}).get("options", {}):
                if vid not in item.get("options", {}):
                    gone.setdefault(vid, now)
            for vid in item.get("options", {}):
                gone.pop(vid, None)
            if not gone:
                opt_gone.pop(key, None)

            state["products"][key] = item  # only changes on real changes, so few commits
            if delivered:
                save_state(state)  # saved straight after each alert, so a later crash can never cause a repeat

    if catch_up:
        stock = (("In stock right now:\n- " + "\n- ".join(in_stock_now)) if in_stock_now
                 else "Everything is sold out at the moment.")
        notify("NeeDoh watcher caught up after a gap",
               "It had been a while since the last successful save, so old changes were skipped. "
               + stock[:3300], priority="default", tags="eyes")
    if new_shops:
        title = "NeeDoh watcher started" if first_run else f"Now also watching {len(new_shops)} more shop(s)"
        stock = ("In stock right now:\n- " + "\n- ".join(in_stock_now)) if in_stock_now \
            else "Everything is sold out at the moment. You'll hear the second that changes."
        notify(title, stock[:3500], priority="default", tags="eyes")

    save_state(state)
    return 0


if __name__ == "__main__":
    sys.exit(main())
