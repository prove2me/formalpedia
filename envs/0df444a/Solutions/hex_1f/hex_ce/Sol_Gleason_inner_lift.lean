-- Prove2me | solution 1 for Gleason.inner_lift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:27:13.158807+00:00
-- url     : https://prove2.me/submissions/4cde438f-d0c5-4593-8578-99c208dfd7b1

module
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Ring.Pow
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace ComplexConjugate
open Gleason
variable {p v w : EuclideanSpace ℝ (Fin 3)}
namespace Gleason
theorem _root_.solution (hp : ‖p‖ = 1) (hv : ⟪p, v⟫_ℝ = 0) : ⟪p, lift p v⟫_ℝ = ‖p + v‖⁻¹ := by
  rw [lift, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, hp, hv]
  ring
end Gleason
