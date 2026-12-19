-- Prove2me | Definitions.hex_67.hex_aa.Def_JwsEd448Enc
-- name    : JwsEd448Enc
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-18T19:22:04.267253+00:00
-- url     : https://prove2.me/theorems/67aaf399-a611-5f31-8e3e-a10ffd400038
-- title:
--   Ed448 byte encodings: points, scalars and signatures (RFC 8032 sections 5.2.2, 5.2.3, 5.2.6, 5.2.7)
-- statement:
--   **Ed448 byte encodings.** Octets are bytes $0,\dots,255$; an octet string is read little-endian: the string $h_0,\dots,h_{k-1}$ stands for the integer $h_0+2^8h_1+\dots+2^{8(k-1)}h_{k-1}$ (`leValue`). `leBytes k n` is the $k$-octet string of $n \bmod 256^k$, least significant octet first. The constants are the field prime $p=2^{448}-2^{224}-1$ and the group order $L=2^{446}-13818066809895115352007386748515426880336692474882178609894547503885$ of Ed448 (RFC 8032 Table 2).
--
--   **Point encoding.** `encodePoint x y` is `leBytes 57 (y + 2^455 · (x mod 2))`: the 57-octet little-endian string of $y$ with the least significant bit of $x$ added as bit 455, the most significant bit of the final octet (RFC 8032 §5.2.2). For $y<p<2^{448}$ the final octet of $y$ alone is zero.
--
--   **Point decoding, step 1.** `splitPoint s` returns nothing unless $s$ has exactly 57 octets. Otherwise let $n$ be the integer it represents; it returns $(n \bmod 2^{455},\ \lfloor n/2^{455}\rfloor)$, that is $y$ with bit 455 cleared and the bit $x_0$, but returns nothing if $n \bmod 2^{455}\ge p$ (RFC 8032 §5.2.3 step 1). Steps 2 to 4 (the square root giving $x$) are not modelled.
--
--   **Scalars.** `encodeScalar S` is `leBytes 57 S`. `decodeScalar s` returns the integer represented by $s$ if $s$ has 57 octets and the integer is below $L$, and nothing otherwise (RFC 8032 §5.2.7 step 1).
--
--   **Signatures.** `sigBytes x y S` is the 57 octets of `encodePoint x y` followed by the 57 octets of `encodeScalar S` (§5.2.6 step 6). `parseSig` returns nothing unless the string has exactly 114 octets; it splits it into the first 57 and the last 57 octets and returns `(splitPoint first, decodeScalar last)` if both succeed, and nothing otherwise (§5.2.7 step 1).
--
--   **Not modelled:** the curve equation, point addition, square roots, the hash, key derivation and the group equation; whether $(x,y)$ is on the curve.
-- source:
--   RFC 8032 (Josefsson, Liusvaara, Jan 2017), https://www.rfc-editor.org/rfc/rfc8032.html, Table 2 (parameters of Ed448), section 5.2.2 (Encoding), 5.2.3 (Decoding, step 1 and step 4), 5.2.6 (Sign, step 6), 5.2.7 (Verify, step 1); the identifier Ed448 for JOSE is RFC 9864 section 2.2 (RFC 9864 does not state the sizes; they are those of RFC 8032)

import Mathlib

/-!
# Ed448 byte encodings: points, scalars and signatures (RFC 8032 sections 5.2, 5.2.2, 5.2.3,
5.2.6, 5.2.7)

Octet strings are lists of bytes `Fin 256`.  Integers are coded little-endian: the 57-octet string
`h[0], ..., h[56]` is the integer `h[0] + 2^8 h[1] + ... + 2^448 h[56]` (section 5.2.2).

`p = 2^448 - 2^224 - 1` is the field prime and
`L = 2^446 - 13818066809895115352007386748515426880336692474882178609894547503885` the group order
of Ed448 (Table 2).

`leBytes k n` is the `k`-octet little-endian string of `n mod 256^k`; `leValue` is the integer
that an octet string represents.

`encodePoint x y` is the 57-octet encoding of the point `(x, y)` of section 5.2.2: the
little-endian coding of `y` in 57 octets (whose final octet is zero for `y < p`), with the least
significant bit of `x` copied to the most significant bit (bit 455) of the final octet.

`splitPoint s` is step 1 of section 5.2.3: it needs 57 octets, reads them as a little-endian
integer, takes bit 455 as `x0` (the least significant bit of the x-coordinate) and the remaining
value, bit 455 cleared, as `y`, and fails if `y >= p`.  It returns `(y, x0)`.  The recovery of `x`
from `y` (a square root modulo `p`, steps 2 to 4) is not modelled.

`encodeScalar S` is the 57-octet little-endian coding of the integer `S`.  `decodeScalar s`
reads a 57-octet string as an integer and fails unless it is below `L` (section 5.2.7 step 1).

`sigBytes x y S` is the signature layout of section 5.2.6 step 6: the 57 octets of the encoded
point `R = (x, y)` followed by the 57 octets of `S`.  `parseSig` is section 5.2.7 step 1: it
needs 114 octets, splits them into two halves, and decodes the first with `splitPoint` and the
second with `decodeScalar`.

Not modelled: the curve equation, point addition, square roots, the hash, the key derivation and
the group equation.
-/

namespace JwsEd448Enc

/-- A byte. -/
abbrev Byte := Fin 256

/-- The field prime of Ed448. -/
def p : ℕ := 2 ^ 448 - 2 ^ 224 - 1

/-- The order of the base point of Ed448. -/
def L : ℕ := 2 ^ 446 - 13818066809895115352007386748515426880336692474882178609894547503885

/-- The byte `n mod 256`. -/
def byteOf (n : ℕ) : Byte := Fin.ofNat 256 n

/-- The `k`-octet little-endian string of `n mod 256^k`, least significant octet first. -/
def leBytes : ℕ → ℕ → List Byte
  | 0, _ => []
  | k + 1, n => byteOf (n % 256) :: leBytes k (n / 256)

/-- The integer represented by a little-endian octet string. -/
def leValue : List Byte → ℕ
  | [] => 0
  | b :: bs => b.val + 256 * leValue bs

/-- The 57-octet encoding of the point `(x, y)`: `y` little-endian, with the least significant
bit of `x` in bit 455. -/
def encodePoint (x y : ℕ) : List Byte := leBytes 57 (y + 2 ^ 455 * (x % 2))

/-- Step 1 of point decoding: `(y, x0)` from a 57-octet string, or `none` if the length is not 57
or the value with bit 455 cleared is at least `p`. -/
def splitPoint (s : List Byte) : Option (ℕ × ℕ) :=
  if s.length = 57 then
    if leValue s % 2 ^ 455 < p then some (leValue s % 2 ^ 455, leValue s / 2 ^ 455) else none
  else none

/-- The 57-octet little-endian encoding of an integer. -/
def encodeScalar (S : ℕ) : List Byte := leBytes 57 S

/-- Decoding of the scalar half of a signature: 57 octets whose value is below `L`. -/
def decodeScalar (s : List Byte) : Option ℕ :=
  if s.length = 57 ∧ leValue s < L then some (leValue s) else none

/-- The 114-octet signature `R || S`, with `R = (x, y)` encoded as a point. -/
def sigBytes (x y S : ℕ) : List Byte := encodePoint x y ++ encodeScalar S

/-- Section 5.2.7 step 1: split 114 octets into two halves; decode the point half and the scalar
half. -/
def parseSig (sig : List Byte) : Option ((ℕ × ℕ) × ℕ) :=
  if sig.length = 114 then
    (splitPoint (sig.take 57)).bind fun r => (decodeScalar (sig.drop 57)).map fun S => (r, S)
  else none

end JwsEd448Enc


