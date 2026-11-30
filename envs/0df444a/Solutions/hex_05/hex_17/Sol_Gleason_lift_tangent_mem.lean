-- Prove2me | solution 1 for Gleason.lift_tangent_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:36:37.260152+00:00
-- url     : https://prove2.me/submissions/3a63cdad-005b-41ee-8203-0000fa21a0db

module
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Ring.Pow
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Theorems.hex_25.hex_dd.Thm_Gleason_lift_mem_northern
public import Theorems.hex_29.hex_a2.Thm_Gleason_lift_ne_pole
public import Theorems.hex_ff.hex_25.Thm_Gleason_inner_pole_tangent
public import Theorems.hex_c6.hex_a8.Thm_Gleason_tangent_ne_zero
public import Theorems.hex_fc.hex_46.Thm_Gleason_orthonormal_triple_iff


set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace ComplexConjugate
open Gleason
variable {p e₁ e₂ : EuclideanSpace ℝ (Fin 3)} (he : Orthonormal ℝ ![p, e₁, e₂])
include he
namespace Gleason
theorem _root_.solution (z : ℂ) (hz : z ≠ 0) :
    lift p (tangent e₁ e₂ z) ∈ northern p ∧ lift p (tangent e₁ e₂ z) ≠ p :=
  have hp : ‖p‖ = 1 := (orthonormal_triple_iff.mp he).1
  ⟨lift_mem_northern hp (inner_pole_tangent he z),
    lift_ne_pole hp (inner_pole_tangent he z) (tangent_ne_zero he hz)⟩
end Gleason
