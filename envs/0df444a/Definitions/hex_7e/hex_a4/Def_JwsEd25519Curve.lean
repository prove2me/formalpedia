-- Prove2me | Definitions.hex_7e.hex_a4.Def_JwsEd25519Curve
-- name    : JwsEd25519Curve
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-19T07:16:40.378168+00:00
-- url     : https://prove2.me/theorems/7ea440c4-89b8-5502-8a4d-6c89f7e8dcaa
-- title:
--   The Ed25519 curve: points, addition law, extended-coordinate formulas and point decoding (RFC 8032 sections 5.1, 5.1.3, 5.1.4)
-- statement:
--   Ed25519 is the twisted Edwards curve $-x^2+y^2=1+d\,x^2y^2$ over $\mathbb{F}_p$, $p=2^{255}-19$, with $d=-121665/121666$ (RFC 8032 Table 1). `Fp` is `ZMod p`; `d` is `-121665 * 121666⁻¹`; `OnCurve P` is the equation for a pair $P=(x,y)$. `add P Q` is the affine addition law $x_3=\frac{x_1y_2+x_2y_1}{1+dx_1x_2y_1y_2}$, $y_3=\frac{y_1y_2+x_1x_2}{1-dx_1x_2y_1y_2}$ (the case $a=-1$); `zero` is the neutral point $(0,1)$ of §5.1.4 and `neg (x,y) = (-x,y)`. `B` is the base point of Table 1.
--
--   `Ext` is a point $(X,Y,Z,T)$ in the extended homogeneous coordinates of §5.1.4 ($x=X/Z$, $y=Y/Z$, $xy=T/Z$). `rfcAdd` and `rfcDbl` are the addition and doubling formulas as printed in §5.1.4 (the sequences $A,B,C,D,E,F,G,H$ and $A,B,C,H,E,G,F$), `toExt` embeds an affine point with $Z=1$, $T=xy$, and `toAff` returns $(X/Z,Y/Z)$.
--
--   `decodePoint s` is §5.1.3: step 1 is `JwsEd25519Enc.splitPoint` (32 octets, bit 255 is $x_0$, the remaining value $y$ must be $<p$); step 2 sets $u=y^2-1$, $v=dy^2+1$ and the candidate $x=uv^3(uv^7)^{(p-5)/8}$; step 3 keeps $x$ if $vx^2=u$, multiplies it by $2^{(p-1)/4}$ if $vx^2=-u$, and fails otherwise; step 4 fails if $x=0$ and $x_0=1$, and otherwise replaces $x$ by $p-x$ (that is $-x$) when $x\bmod 2\neq x_0$. `encode P` is the encoding of §5.1.2 of the canonical representatives of the coordinates.
--
--   Not modelled: scalar multiplication, the order of $B$, the cofactor, hashing, signing and verification.
-- source:
--   RFC 8032 (Josefsson, Liusvaara, Jan 2017), https://www.rfc-editor.org/rfc/rfc8032.html, Table 1 (p, d, B), section 5.1.2 (encoding), 5.1.3 (decoding), 5.1.4 (point addition and doubling)

import Mathlib
import Definitions.hex_89.hex_20.Def_JwsEd25519Enc

/-!
# The Ed25519 curve: points, addition and point decoding (RFC 8032 sections 5.1, 5.1.3, 5.1.4)

The field is `Fp = ZMod p` with `p = 2^255 - 19` (the constant `p` of `JwsEd25519Enc`), and the
curve is the twisted Edwards curve `-x^2 + y^2 = 1 + d x^2 y^2` with `d = -121665 / 121666`
(Table 1; the inverse is the field inverse of `ZMod p`, which is the genuine inverse because `p` is
prime).  `OnCurve P` says that the pair `P = (x, y)` satisfies the equation.

`add P Q` is the affine addition law of twisted Edwards curves with `a = -1`:
`x3 = (x1 y2 + x2 y1) / (1 + d x1 x2 y1 y2)`, `y3 = (y1 y2 + x1 x2) / (1 - d x1 x2 y1 y2)`.
`zero = (0, 1)` is the neutral point and `neg (x, y) = (-x, y)`.  `B` is the base point of Table 1.

`Ext` is a point in the extended homogeneous coordinates `(X, Y, Z, T)` of section 5.1.4, with
`x = X / Z`, `y = Y / Z`, `x y = T / Z`.  `rfcAdd` and `rfcDbl` are the addition and doubling
formulas printed in section 5.1.4, step by step, and `toExt`, `toAff` convert between the two
representations.

`decodePoint s` is the point decoding of section 5.1.3: step 1 is `JwsEd25519Enc.splitPoint`
(32 octets, `y < p`, the sign bit `x0`); step 2 forms `u = y^2 - 1`, `v = d y^2 + 1` and the
candidate root `x = u v^3 (u v^7)^((p-5)/8)`; step 3 accepts `x` if `v x^2 = u`, multiplies it by
`2^((p-1)/4)` if `v x^2 = -u`, and fails otherwise; step 4 fails if `x = 0` and `x0 = 1`, and
otherwise replaces `x` by `p - x` (that is `-x`) when `x0` differs from `x mod 2`.
`encode P` is the encoding of section 5.1.2 of the pair of canonical representatives.

Not modelled: scalar multiplication, the order of `B`, the cofactor, hashing and signing.
-/

namespace JwsEd25519Curve

open JwsEd25519Enc

/-- The field of Ed25519. -/
abbrev Fp : Type := ZMod p

/-- The curve constant `d = -121665 / 121666`. -/
def d : Fp := -121665 * (121666 : Fp)⁻¹

/-- The curve equation `-x^2 + y^2 = 1 + d x^2 y^2`. -/
def OnCurve (P : Fp × Fp) : Prop := -P.1 ^ 2 + P.2 ^ 2 = 1 + d * P.1 ^ 2 * P.2 ^ 2

/-- The affine addition law. -/
def add (P Q : Fp × Fp) : Fp × Fp :=
  ((P.1 * Q.2 + Q.1 * P.2) * (1 + d * P.1 * Q.1 * P.2 * Q.2)⁻¹,
   (P.2 * Q.2 + P.1 * Q.1) * (1 - d * P.1 * Q.1 * P.2 * Q.2)⁻¹)

/-- The neutral point. -/
def zero : Fp × Fp := (0, 1)

/-- The negative of a point. -/
def neg (P : Fp × Fp) : Fp × Fp := (-P.1, P.2)

/-- The base point of Table 1. -/
def B : Fp × Fp :=
  (15112221349535400772501151409588531511454012693041857206046113283949847762202,
   46316835694926478169428394003475163141307993866256225615783033603165251855960)

/-- A point in extended homogeneous coordinates. -/
structure Ext where
  X : Fp
  Y : Fp
  Z : Fp
  T : Fp

/-- The addition formulas of section 5.1.4. -/
def rfcAdd (P Q : Ext) : Ext :=
  let A := (P.Y - P.X) * (Q.Y - Q.X)
  let B := (P.Y + P.X) * (Q.Y + Q.X)
  let C := P.T * 2 * d * Q.T
  let D := P.Z * 2 * Q.Z
  let E := B - A
  let F := D - C
  let G := D + C
  let H := B + A
  ⟨E * F, G * H, F * G, E * H⟩

/-- The doubling formulas of section 5.1.4. -/
def rfcDbl (P : Ext) : Ext :=
  let A := P.X ^ 2
  let B := P.Y ^ 2
  let C := 2 * P.Z ^ 2
  let H := A + B
  let E := H - (P.X + P.Y) ^ 2
  let G := A - B
  let F := C + G
  ⟨E * F, G * H, F * G, E * H⟩

/-- An affine point as an extended point with `Z = 1` and `T = x y`. -/
def toExt (P : Fp × Fp) : Ext := ⟨P.1, P.2, 1, P.1 * P.2⟩

/-- The affine point `(X / Z, Y / Z)` of an extended point. -/
def toAff (E : Ext) : Fp × Fp := (E.X * E.Z⁻¹, E.Y * E.Z⁻¹)

/-- Point decoding, section 5.1.3. -/
def decodePoint (s : List Byte) : Option (Fp × Fp) :=
  (splitPoint s).bind fun r =>
    let y : Fp := (r.1 : Fp)
    let u : Fp := y ^ 2 - 1
    let v : Fp := d * y ^ 2 + 1
    let x : Fp := u * v ^ 3 * (u * v ^ 7) ^ ((p - 5) / 8)
    let fin : Fp → Option (Fp × Fp) := fun x =>
      if x = 0 ∧ r.2 = 1 then none
      else if x.val % 2 = r.2 then some (x, y) else some (-x, y)
    if v * x ^ 2 = u then fin x
    else if v * x ^ 2 = -u then fin (x * 2 ^ ((p - 1) / 4))
    else none

/-- The 32-octet encoding of a point, section 5.1.2. -/
def encode (P : Fp × Fp) : List Byte := encodePoint P.1.val P.2.val

end JwsEd25519Curve


