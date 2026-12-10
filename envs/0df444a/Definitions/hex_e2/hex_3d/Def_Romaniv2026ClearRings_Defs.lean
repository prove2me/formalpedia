-- Prove2me | Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs
-- name    : Romaniv2026ClearRings_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:31:03.450328+00:00
-- url     : https://prove2.me/theorems/e23d2a8d-fed5-57ff-89ff-6f6a1c460273
-- title:
--   Clear rings: unit-regular, clear, clean, 2-good, unit-clean elements; stable range conditions; clear ideals; elementary divisor domains; full matrices
-- statement:
--   Unit-regular element r = r v r with v a unit; clear element a = r + u with r unit-regular and u a unit; non-trivially clear (r nonzero, not a unit); clean; 2-good; left unit-clean a = e v + u; right unit-clean a = w f + u; clear ring; 2-good ring; right and left stable range one; right and left unit-regular stable range one; right idempotent and unit stable range one; clear two-sided ideal; semilocal commutative ring; Kaplansky elementary divisor domain (diagonal reduction of every rectangular matrix with a divisibility chain); full matrix (generates M_n(R) as a two-sided ideal).
-- source:
--   O. Romaniv, Clear Rings, Unit-Regular Stable Range One, and Peirce-Schur Decompositions, arXiv:2612.09557v1 (2026), Section 1 (terminology), Section 2 (stable range conditions), Section 3 (full matrices, elementary divisor domains), Section 4 (clear ideals)

import Mathlib

/-!
# Definitions for Romaniv (2026), clear rings and unit-regular stable range one

O. Romaniv, "Clear Rings, Unit-Regular Stable Range One, and Peirce-Schur Decompositions",
arXiv:2612.09557v1 (2026).

`R` is an associative ring with identity. Units are elements `u` with `IsUnit u`. The conditions
`aR + bR = R` and `Ra + Rb = R` are written with explicit witnesses: `a x + b y = 1` and
`x a + y b = 1`. The definitions of unit-regular, clear and 2-good elements follow the style of
the earlier mission on Romaniv and Sagan (2026) in this workspace (`Def_RomanivSagan2026_Defs`).
-/

namespace Romaniv2026ClearRings

open Matrix

section Ring

variable {R : Type*} [Ring R]

/-- `r` is unit-regular: `r = r v r` for some unit `v`. -/
def IsUnitRegular (r : R) : Prop := ∃ v : R, IsUnit v ∧ r * v * r = r

/-- `a` is clear (G-clean): `a = r + u` with `r` unit-regular and `u` a unit. -/
def IsClear (a : R) : Prop := ∃ r u : R, IsUnitRegular r ∧ IsUnit u ∧ a = r + u

/-- `a` is non-trivially clear: `a = r + u` with `r` unit-regular, `r ≠ 0`, `r` not a unit, and
`u` a unit. -/
def IsNontriviallyClear (a : R) : Prop :=
  ∃ r u : R, IsUnitRegular r ∧ r ≠ 0 ∧ ¬ IsUnit r ∧ IsUnit u ∧ a = r + u

/-- `a` is clean: `a = e + u` with `e` idempotent and `u` a unit. -/
def IsClean (a : R) : Prop := ∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ a = e + u

/-- `a` is 2-good: a sum of two units. -/
def IsTwoGood (a : R) : Prop := ∃ u v : R, IsUnit u ∧ IsUnit v ∧ a = u + v

/-- `a` is left unit-clean: `a = e v + u` with `e` idempotent and `u, v` units. -/
def IsLeftUnitClean (a : R) : Prop :=
  ∃ e u v : R, IsIdempotentElem e ∧ IsUnit u ∧ IsUnit v ∧ a = e * v + u

/-- `a` is right unit-clean: `a = w f + u` with `f` idempotent and `u, w` units. -/
def IsRightUnitClean (a : R) : Prop :=
  ∃ f u w : R, IsIdempotentElem f ∧ IsUnit u ∧ IsUnit w ∧ a = w * f + u

/-- `R` is a clear ring: every element is clear. -/
def IsClearRing (R : Type*) [Ring R] : Prop := ∀ a : R, IsClear a

/-- `R` is a 2-good ring: every element is a sum of two units. -/
def IsTwoGoodRing (R : Type*) [Ring R] : Prop := ∀ a : R, IsTwoGood a

/-- Right stable range one: `aR + bR = R` implies `a + b z` is a unit for some `z`. -/
def RightStableRangeOne (R : Type*) [Ring R] : Prop :=
  ∀ a b x y : R, a * x + b * y = 1 → ∃ z : R, IsUnit (a + b * z)

/-- Left stable range one: `Ra + Rb = R` implies `a + z b` is a unit for some `z`. -/
def LeftStableRangeOne (R : Type*) [Ring R] : Prop :=
  ∀ a b x y : R, x * a + y * b = 1 → ∃ z : R, IsUnit (a + z * b)

/-- Right unit-regular stable range one, `ursr_R(R) = 1`: `aR + bR = R` implies `a + b r` is a
unit for some unit-regular `r`. -/
def RightURSROne (R : Type*) [Ring R] : Prop :=
  ∀ a b x y : R, a * x + b * y = 1 → ∃ r : R, IsUnitRegular r ∧ IsUnit (a + b * r)

/-- Left unit-regular stable range one, `ursr_L(R) = 1`: `Ra + Rb = R` implies `a + s b` is a
unit for some unit-regular `s`. -/
def LeftURSROne (R : Type*) [Ring R] : Prop :=
  ∀ a b x y : R, x * a + y * b = 1 → ∃ s : R, IsUnitRegular s ∧ IsUnit (a + s * b)

/-- Right idempotent stable range one, `isr(R) = 1` (Chen). -/
def RightISROne (R : Type*) [Ring R] : Prop :=
  ∀ a b x y : R, a * x + b * y = 1 → ∃ e : R, IsIdempotentElem e ∧ IsUnit (a + b * e)

/-- Right unit stable range one, `usr(R) = 1` (Goodearl and Menal). -/
def RightUSROne (R : Type*) [Ring R] : Prop :=
  ∀ a b x y : R, a * x + b * y = 1 → ∃ u : R, IsUnit u ∧ IsUnit (a + b * u)

/-- A two-sided ideal `I` is a clear ideal: every element of `I` is clear in `R`. -/
def IsClearIdeal (I : TwoSidedIdeal R) : Prop := ∀ x ∈ I, IsClear x

end Ring

/-- A commutative ring is semilocal: it has finitely many maximal ideals. -/
def IsSemilocal (R : Type*) [CommRing R] : Prop := {M : Ideal R | M.IsMaximal}.Finite

/-- A commutative domain is an elementary divisor domain (Kaplansky): every rectangular matrix
admits a diagonal reduction `P A Q = D` with `P, Q` invertible, `D` diagonal and
`d₁ ∣ d₂ ∣ ⋯`. -/
def IsElementaryDivisorDomain (R : Type*) [CommRing R] [IsDomain R] : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) R),
    ∃ (P : Matrix (Fin m) (Fin m) R) (Q : Matrix (Fin n) (Fin n) R), IsUnit P ∧ IsUnit Q ∧
      (∀ (i : Fin m) (j : Fin n), i.val ≠ j.val → (P * A * Q) i j = 0) ∧
      ∀ (i j : Fin m) (i' j' : Fin n), i.val = i'.val → j.val = j'.val → i.val ≤ j.val →
        (P * A * Q) i i' ∣ (P * A * Q) j j'

/-- A matrix is full: the two-sided ideal it generates in `M_n(R)` is the whole ring. -/
def IsFull {R : Type*} [Ring R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Prop :=
  TwoSidedIdeal.span {A} = ⊤

end Romaniv2026ClearRings


