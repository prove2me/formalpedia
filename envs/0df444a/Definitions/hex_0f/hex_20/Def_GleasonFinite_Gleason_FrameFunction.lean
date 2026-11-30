-- Prove2me | Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
-- name    : GleasonFinite_Gleason_FrameFunction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T08:36:50.897226+00:00
-- url     : https://prove2.me/theorems/0f200c13-6dca-47ec-bb0c-a971e0bb6100
-- title:
--   Frame Function
-- statement:
--   Definitions and structural lemmas for Frame Function, from Zayn Blore (zblore/gleason-finite-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Gleason's theorem in finite-dimensional complex Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
set_option autoImplicit false
@[expose] public section
@[expose] public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
namespace Gleason
variable {N : ℕ}
noncomputable def invSqrtTwo : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
noncomputable def crossTerm (f : EuclideanSpace ℂ (Fin N) → ℝ) (x y : EuclideanSpace ℂ (Fin N)) :
    ℝ :=
  f (invSqrtTwo • (x + y)) - (f x + f y) / 2
def IsRealPlaneRegular (f : EuclideanSpace ℂ (Fin N) → ℝ) : Prop :=
  ∀ x y : EuclideanSpace ℂ (Fin N), Orthonormal ℂ ![x, y] → ∀ α β : ℝ, α ^ 2 + β ^ 2 = 1 →
    f ((α : ℂ) • x + (β : ℂ) • y) = f x * α ^ 2 + f y * β ^ 2 + 2 * α * β * crossTerm f x y
namespace ProjectionPackage
variable (OP : ProjectionPackage N)
noncomputable def planeCoeff (x y : EuclideanSpace ℂ (Fin N)) : ℂ :=
  (((OP.frame (invSqrtTwo • (x + y))
      - OP.frame (invSqrtTwo • (Complex.I • (x - y)))) / 2 : ℝ) : ℂ)
    + Complex.I * ((crossTerm OP.frame (invSqrtTwo • (x + y))
      (invSqrtTwo • (Complex.I • (x - y))) : ℝ) : ℂ)
noncomputable def ext (v : EuclideanSpace ℂ (Fin N)) : ℝ :=
  ‖v‖ ^ 2 * OP.frame (((‖v‖⁻¹ : ℝ) : ℂ) • v)
end ProjectionPackage
end Gleason
end


