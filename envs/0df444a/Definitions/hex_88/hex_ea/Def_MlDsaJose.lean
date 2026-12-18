-- Prove2me | Definitions.hex_88.hex_ea.Def_MlDsaJose
-- name    : MlDsaJose
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-18T02:42:14.456818+00:00
-- url     : https://prove2.me/theorems/88ead447-e82e-513b-9273-3f111e4d4b48
-- title:
--   ML-DSA message format and base64url encoding for JOSE (FIPS 204 Algorithms 2 to 4, RFC 9964, RFC 7515)
-- statement:
--   **ML-DSA message formatting and the JOSE signature encoding.** A byte is a number in $\{0,\dots,255\}$. For a context string $ctx$ (a list of bytes) and a message $M$ (a list of bytes), `pureMsg ctx M` is the byte string $M'=0\,\|\,|ctx|\,\|\,ctx\,\|\,M$, where $|ctx|$ is written as one byte, and it is undefined (`none`, the algorithms' $\bot$) when $|ctx|>255$ (FIPS 204 Algorithms 2 and 3, lines 1 to 3 and 10 or 5). `prehashMsg ctx oid ph` is $1\,\|\,|ctx|\,\|\,ctx\,\|\,\mathrm{OID}\,\|\,\mathrm{PH}_M$ under the same length rule (Algorithm 4, line 23). `b64` is base64url without padding (RFC 7515 Section 2, RFC 4648 Sections 4 and 5): the bytes are cut into groups of three, each group of $24$ bits becomes four $6$-bit symbols read from the left, and a last group of one or two bytes is padded on the right with zero bits to a multiple of $6$ bits and becomes two or three symbols; a symbol is its index in the alphabet $A$–$Z$, $a$–$z$, $0$–$9$, `-`, `_` (indices $0$ to $63$), and no `=` is written. Not modeled: the conversion of the prefix to bits (`BytesToBits`), the signing algorithms, the choice of the pre-hash function, the alphabet characters themselves and decoding.
-- source:
--   NIST FIPS 204 (Aug 13 2024), https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf, Algorithms 2, 3 and 4 (Sections 5.2 to 5.4), Table 2; RFC 9964 Sections 4 and 5; RFC 7515 Section 2; RFC 4648 Sections 4 and 5

import Mathlib

/-!
# ML-DSA message formatting and the JOSE signature encoding
(NIST FIPS 204 Algorithms 2, 3, 4; RFC 9964 Section 5; RFC 7515 Section 2)

`pureMsg ctx M` is the message `M'` that `ML-DSA.Sign` and `ML-DSA.Verify` (Algorithms 2 and 3,
line 10 and line 5) pass to the internal algorithms: the byte `0`, the one-byte length of the
context, the context, then the message; it is `none` (the algorithms' `⊥`) if the context is
longer than 255 bytes. `prehashMsg ctx oid ph` is the message of `HashML-DSA.Sign` (Algorithm 4,
line 23): the byte `1`, the context length byte, the context, the DER-encoded OID of the
pre-hash function and the pre-hash digest.

`b64` is base64url without padding (RFC 7515 Section 2): every three bytes become four
symbols, and a final group of one or two bytes becomes two or three symbols.
The symbol values are the indices `0..63` of the alphabet `A-Z a-z 0-9 - _`.

Not modeled: `BytesToBits` (the conversion of the prefix to bits), the signing algorithms
themselves, the choice of the pre-hash function, the alphabet characters and decoding.
-/

namespace MlDsaJose

/-- A byte. -/
abbrev Byte := Fin 256

/-- `IntegerToBytes(n, 1)` for `n < 256`: the single byte holding `n`. -/
def byteOf (n : ℕ) : Byte := Fin.ofNat 256 n

/-- Message `M'` of `ML-DSA.Sign` and `ML-DSA.Verify`
(`0 ∥ |ctx| ∥ ctx ∥ M`), or `none` if `|ctx| > 255`. -/
def pureMsg (ctx M : List Byte) : Option (List Byte) :=
  if ctx.length > 255 then none else some (byteOf 0 :: byteOf ctx.length :: (ctx ++ M))

/-- Message `M'` of `HashML-DSA.Sign` (`1 ∥ |ctx| ∥ ctx ∥ OID ∥ PH_M`), or `none` if
`|ctx| > 255`. -/
def prehashMsg (ctx oid ph : List Byte) : Option (List Byte) :=
  if ctx.length > 255 then none else
    some (byteOf 1 :: byteOf ctx.length :: (ctx ++ (oid ++ ph)))

/-- The base64url symbol (index in `0..63`) of a number. -/
def sym (n : ℕ) : Fin 64 := Fin.ofNat 64 n

/-- Base64url encoding without padding of a byte string, as a list of alphabet indices. -/
def b64 : List Byte → List (Fin 64)
  | a :: b :: c :: rest =>
      sym (a.val / 4) :: sym ((a.val % 4) * 16 + b.val / 16) ::
        sym ((b.val % 16) * 4 + c.val / 64) :: sym (c.val % 64) :: b64 rest
  | [a, b] => [sym (a.val / 4), sym ((a.val % 4) * 16 + b.val / 16), sym ((b.val % 16) * 4)]
  | [a] => [sym (a.val / 4), sym ((a.val % 4) * 16)]
  | [] => []

end MlDsaJose


