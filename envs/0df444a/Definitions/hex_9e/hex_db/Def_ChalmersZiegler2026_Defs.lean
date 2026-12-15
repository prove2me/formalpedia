-- Prove2me | Definitions.hex_9e.hex_db.Def_ChalmersZiegler2026_Defs
-- name    : ChalmersZiegler2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T20:25:30.950621+00:00
-- url     : https://prove2.me/theorems/9edb0b0d-87c8-52d1-be9d-9a04f8839271
-- title:
--   Manhattan distance, l1 equilateral sets, torus distance, signed basis, the introductory example, binary characters and Psi_v
-- statement:
--   l1dist is the Manhattan distance on R^d; IsL1Equilateral A says distinct points of A are at l1 distance 1; torusDist sums the UnitAddCircle norms (cyclic distances) of coordinate differences; IsTorusEquilateral says all distinct pairs share one positive torus distance; signedBasis d is {+-e_i/2}; introPoint is the 15-point example of the Introduction in Z^51 (6 row and 7 column incidence vectors of a 7 x 7 array, extension coordinate 49, final coordinate 50, points a and b); binChar b x = (-1)^(b . x) on (Z/2)^n; IsSign s means s = 1 or s = -1; psiMap J v w = J(w^2 + v w).
-- source:
--   L. R. Chalmers and A. S. Ziegler, Kusner's conjecture is false for p = 1: Equilateral sets beyond every linear bound, arXiv:2612.20038 (2026), Sections 1 to 4

import Mathlib

/-!
# Definitions for Chalmers and Ziegler, "Kusner's conjecture is false for p = 1"

Source: L. R. Chalmers and A. S. Ziegler, *Kusner's conjecture is false for p = 1:
Equilateral sets beyond every linear bound*, arXiv:2612.20038 (2026).

Everything here is a plain definition; no theorems are asserted.
-/

set_option autoImplicit false

namespace ChalmersZiegler2026

/-- The Manhattan (`ℓ₁`) distance on `ℝ^d`. -/
noncomputable def l1dist {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ j, |x j - y j|

/-- A finite set `A ⊂ ℝ^d` is equilateral at distance one in `ℓ₁^d`:
every two distinct points are at Manhattan distance exactly `1`. -/
def IsL1Equilateral {d : ℕ} (A : Finset (Fin d → ℝ)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → l1dist x y = 1

/-- The sum of cyclic distances on the torus `T^d = (ℝ/ℤ)^d`; the cyclic distance of one
coordinate is the norm on `UnitAddCircle = ℝ/ℤ`, i.e. the distance to the nearest integer. -/
noncomputable def torusDist {d : ℕ} (x y : Fin d → UnitAddCircle) : ℝ :=
  ∑ j, ‖x j - y j‖

/-- A finite set in the torus is equilateral (for the sum of cyclic distances) when all
distances between distinct points equal one common positive value. -/
def IsTorusEquilateral {d : ℕ} (B : Finset (Fin d → UnitAddCircle)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ B, ∀ y ∈ B, x ≠ y → torusDist x y = δ

/-- The scaled signed basis `{± e_i / 2}` of `ℝ^d`. -/
noncomputable def signedBasis (d : ℕ) : Finset (Fin d → ℝ) :=
  Finset.univ.image (fun p : Fin d × Bool =>
    fun j => if j = p.1 then (if p.2 then (1 / 2 : ℝ) else -(1 / 2)) else 0)

/-- The introductory example of the paper (15 points in `ℤ^51`, before division by 14).
Coordinates `7 r + c` (`r, c < 7`) index the cells of a `7 × 7` array; coordinate `49`
is the extension coordinate and coordinate `50` the final coordinate.
Points `0, …, 5` are the incidence vectors of rows `0, …, 5` (extended by `1`, final
value `6`); points `6, …, 12` are the incidence vectors of columns `0, …, 6`
(extended by `0`, final value `7`); point `13` is `a` (all zero) and point `14` is `b`
(zero on the array, extension `1`, final value `13`). -/
def introPoint (p : Fin 15) (q : Fin 51) : ℤ :=
  if q.val < 49 then
    (if p.val < 6 then (if q.val / 7 = p.val then 1 else 0)
     else if p.val < 13 then (if q.val % 7 = p.val - 6 then 1 else 0)
     else 0)
  else if q.val = 49 then
    (if p.val < 6 then 1 else if p.val < 13 then 0 else if p.val = 13 then 0 else 1)
  else
    (if p.val < 6 then 6 else if p.val < 13 then 7 else if p.val = 13 then 0 else 13)

/-- The character `χ_b(x) = (-1)^{b(x)}` of the binary vector space `V = (ZMod 2)^n`,
with the dual identified with `V` through the dot product. -/
def binChar {n : ℕ} (b x : Fin n → ZMod 2) : ℝ :=
  if b ⬝ᵥ x = 0 then 1 else -1

/-- A real number is a sign when it is `1` or `-1`. -/
def IsSign (s : ℝ) : Prop := s = 1 ∨ s = -1

/-- The map `Ψ_v(w) = J(w² + v w)` of Section 4, for a binary linear map `J : D → E`. -/
def psiMap {D E : Type*} [Field D] [AddCommGroup E] (J : D →+ E) (v w : D) : E :=
  J (w ^ 2 + v * w)

end ChalmersZiegler2026


