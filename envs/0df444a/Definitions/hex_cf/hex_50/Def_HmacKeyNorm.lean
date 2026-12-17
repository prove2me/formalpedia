-- Prove2me | Definitions.hex_cf.hex_50.Def_HmacKeyNorm
-- name    : HmacKeyNorm
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-17T19:06:07.75988+00:00
-- url     : https://prove2.me/theorems/cf5024c4-9f2f-5f9e-8976-f416bbe76da2
-- title:
--   HMAC key normalization (RFC 2104 section 2)
-- statement:
--   **HMAC key normalization.** Fix a hash function $H$ on strings of symbols, a block width $B$, and a padding symbol $z$ (for bytes, $z=0$). For a key $K$ of length $|K|$, RFC 2104 first replaces a key longer than the block by its hash, and then right-pads with zero symbols up to the block width:
--
--   $$K' = \begin{cases} H(K) & \text{if } |K| > B,\\ K & \text{if } |K| \le B,\end{cases}\qquad \operatorname{normalize}(H,B,z,K) = K' \mathbin{\Vert} z^{\,B-|K'|},$$
--
--   where $B-|K'|$ is truncated subtraction, so nothing is removed from a string that is already at least $B$ symbols long. The definition only models this one preparation step. It makes no statement about the security of HMAC, about any concrete hash such as SHA-2, or about the minimum key lengths required by JWS (RFC 7518 section 3.2).
-- source:
--   RFC 2104 (Krawczyk, Bellare, Canetti 1997), https://www.rfc-editor.org/rfc/rfc2104.html#section-2, section 2, paragraph on key length and step (1); block widths: RFC 6234 and RFC 4231 section 4.7

import Mathlib

/-!
# HMAC key normalization (RFC 2104, section 2)

Octet strings are lists over a symbol type `α` with a distinguished zero symbol `z`
(in practice `UInt8` and `0`).  `H` is an abstract hash function on such lists and `B` is the
hash block width.  RFC 2104 section 2: a key longer than `B` is first replaced by the hash of the
key; the result is then right-padded with zero symbols up to exactly `B` symbols.  A key of length
at most `B` is only padded.

This models key normalization only.  It says nothing about the security of HMAC, about SHA-2,
or about the minimum key lengths that JWS imposes (RFC 7518 section 3.2).
-/

namespace HmacKeyNorm

variable {α : Type}

/-- Key normalization of RFC 2104 section 2: hash a key longer than `B`, then right-pad with `z`
up to `B` symbols. -/
def normalize (H : List α → List α) (B : Nat) (z : α) (K : List α) : List α :=
  let K' := if B < K.length then H K else K
  K' ++ List.replicate (B - K'.length) z

end HmacKeyNorm


