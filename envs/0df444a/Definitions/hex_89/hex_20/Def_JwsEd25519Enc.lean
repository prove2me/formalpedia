-- Prove2me | Definitions.hex_89.hex_20.Def_JwsEd25519Enc
-- name    : JwsEd25519Enc
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-19T06:06:00.50009+00:00
-- url     : https://prove2.me/theorems/8920b7fa-2074-5a6f-9291-14fc5d2517e9
-- title:
--   Ed25519 byte encodings: points, scalars and signatures (RFC 8032 sections 5.1.2, 5.1.3, 5.1.6, 5.1.7)
-- statement:
--   **Ed25519 byte encodings.** Octets are bytes $0,\dots,255$; an octet string is read little-endian: the string $h_0,\dots,h_{k-1}$ stands for the integer $h_0+2^8h_1+\dots+2^{8(k-1)}h_{k-1}$ (`leValue`). `leBytes k n` is the $k$-octet string of $n \bmod 256^k$, least significant octet first. The constants are the field prime $p=2^{255}-19$ and the group order $L=2^{252}+27742317777372353535851937790883648493$ of Ed25519 (RFC 8032 Table 1).
--
--   **Point encoding.** `encodePoint x y` is `leBytes 32 (y + 2^255 · (x mod 2))`: the 32-octet little-endian string of $y$ with the least significant bit of $x$ added as bit 255, the most significant bit of the final octet (RFC 8032 §5.1.2). For $y<p<2^{255}$ the most significant bit of $y$ alone, bit 255, is zero.
--
--   **Point decoding, step 1.** `splitPoint s` returns nothing unless $s$ has exactly 32 octets. Otherwise let $n$ be the integer it represents; it returns $(n \bmod 2^{255},\ \lfloor n/2^{255}\rfloor)$, that is $y$ with bit 255 cleared and the bit $x_0$, but returns nothing if $n \bmod 2^{255}\ge p$ (RFC 8032 §5.1.3 step 1). Steps 2 to 4 (the square root giving $x$, and the rejection of $x=0$ with $x_0=1$) are not modelled.
--
--   **Scalars.** `encodeScalar S` is `leBytes 32 S`. `decodeScalar s` returns the integer represented by $s$ if $s$ has 32 octets and the integer is below $L$, and nothing otherwise (RFC 8032 §5.1.7 step 1).
--
--   **Signatures.** `sigBytes x y S` is the 32 octets of `encodePoint x y` followed by the 32 octets of `encodeScalar S` (§5.1.6 step 6). `parseSig` returns nothing unless the string has exactly 64 octets; it splits it into the first 32 and the last 32 octets and returns `(splitPoint first, decodeScalar last)` if both succeed, and nothing otherwise (§5.1.7 step 1).
--
--   **Not modelled:** the curve equation, point addition, square roots, the hash, key derivation and the group equation; whether $(x,y)$ is on the curve.
-- source:
--   RFC 8032 (Josefsson, Liusvaara, Jan 2017), https://www.rfc-editor.org/rfc/rfc8032.html, Table 1 (parameters of Ed25519), section 5.1.2 (Encoding), 5.1.3 (Decoding, step 1 and step 4), 5.1.6 (Sign, step 6), 5.1.7 (Verify, step 1); the identifier Ed25519 for JOSE is RFC 9864 section 2.2 (RFC 9864 does not state the sizes; they are those of RFC 8032)

import Mathlib

/-!
# Ed25519 byte encodings: points, scalars and signatures (RFC 8032 sections 5.1, 5.1.2, 5.1.3,
5.1.6, 5.1.7)

Octet strings are lists of bytes `Fin 256`.  Integers are coded little-endian: the 32-octet string
`h[0], ..., h[31]` is the integer `h[0] + 2^8 h[1] + ... + 2^248 h[31]` (section 5.1.2).

`p = 2^255 - 19` is the field prime and `L = 2^252 + 27742317777372353535851937790883648493` the
order of the base point of Ed25519 (Table 1).

`leBytes k n` is the `k`-octet little-endian string of `n mod 256^k`; `leValue` is the integer
that an octet string represents.

`encodePoint x y` is the 32-octet encoding of the point `(x, y)` of section 5.1.2: the
little-endian coding of `y` in 32 octets (whose most significant bit is zero for `y < p`), with the
least significant bit of `x` copied to the most significant bit (bit 255) of the final octet.

`splitPoint s` is step 1 of section 5.1.3: it needs 32 octets, reads them as a little-endian
integer, takes bit 255 as `x0` (the least significant bit of the x-coordinate) and the remaining
value, bit 255 cleared, as `y`, and fails if `y >= p`.  It returns `(y, x0)`.  The recovery of `x`
from `y` (a square root modulo `p`, steps 2 to 4) is not modelled.

`encodeScalar S` is the 32-octet little-endian coding of the integer `S`.  `decodeScalar s`
reads a 32-octet string as an integer and fails unless it is below `L` (section 5.1.7 step 1).

`sigBytes x y S` is the signature layout of section 5.1.6 step 6: the 32 octets of the encoded
point `R = (x, y)` followed by the 32 octets of `S`.  `parseSig` is section 5.1.7 step 1: it
needs 64 octets, splits them into two halves, and decodes the first with `splitPoint` and the
second with `decodeScalar`.

Not modelled: the curve equation, point addition, square roots, the hash, the key derivation and
the group equation.
-/

namespace JwsEd25519Enc

/-- A byte. -/
abbrev Byte := Fin 256

/-- The field prime of Ed25519. -/
def p : ℕ := 2 ^ 255 - 19

/-- The order of the base point of Ed25519. -/
def L : ℕ := 2 ^ 252 + 27742317777372353535851937790883648493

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

/-- The 32-octet encoding of the point `(x, y)`: `y` little-endian, with the least significant
bit of `x` in bit 255. -/
def encodePoint (x y : ℕ) : List Byte := leBytes 32 (y + 2 ^ 255 * (x % 2))

/-- Step 1 of point decoding: `(y, x0)` from a 32-octet string, or `none` if the length is not 32
or the value with bit 255 cleared is at least `p`. -/
def splitPoint (s : List Byte) : Option (ℕ × ℕ) :=
  if s.length = 32 then
    if leValue s % 2 ^ 255 < p then some (leValue s % 2 ^ 255, leValue s / 2 ^ 255) else none
  else none

/-- The 32-octet little-endian encoding of an integer. -/
def encodeScalar (S : ℕ) : List Byte := leBytes 32 S

/-- Decoding of the scalar half of a signature: 32 octets whose value is below `L`. -/
def decodeScalar (s : List Byte) : Option ℕ :=
  if s.length = 32 ∧ leValue s < L then some (leValue s) else none

/-- The 64-octet signature `R || S`, with `R = (x, y)` encoded as a point. -/
def sigBytes (x y S : ℕ) : List Byte := encodePoint x y ++ encodeScalar S

/-- Section 5.1.7 step 1: split 64 octets into two halves; decode the point half and the scalar
half. -/
def parseSig (sig : List Byte) : Option ((ℕ × ℕ) × ℕ) :=
  if sig.length = 64 then
    (splitPoint (sig.take 32)).bind fun r => (decodeScalar (sig.drop 32)).map fun S => (r, S)
  else none

end JwsEd25519Enc


