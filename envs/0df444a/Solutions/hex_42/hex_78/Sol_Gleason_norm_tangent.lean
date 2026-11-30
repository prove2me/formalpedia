-- Prove2me | solution 1 for Gleason.norm_tangent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:22:57.384589+00:00
-- url     : https://prove2.me/submissions/7cb30bae-1c43-4537-82bd-129b0fba0454

module
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Ring.Pow
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Theorems.hex_9b.hex_60.Thm_Gleason_norm_sq_tangent

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace ComplexConjugate
open Gleason
variable {p e₁ e₂ : EuclideanSpace ℝ (Fin 3)} (he : Orthonormal ℝ ![p, e₁, e₂])
include he
namespace Gleason
theorem _root_.solution (z : ℂ) : ‖tangent e₁ e₂ z‖ = ‖z‖ := by
  have h := norm_sq_tangent he z
  have := norm_nonneg (tangent e₁ e₂ z)
  have := norm_nonneg z
  nlinarith
end Gleason
