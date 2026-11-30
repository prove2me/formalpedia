-- Prove2me | solution 1 for Gleason.lift_ne_pole
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:25:18.133234+00:00
-- url     : https://prove2.me/submissions/7313edb1-7e72-42c4-97fd-7946ef0dfa40

module
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Ring.Pow
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Theorems.hex_92.hex_da.Thm_Gleason_norm_sq_add_of_inner_zero
public import Theorems.hex_1f.hex_ce.Thm_Gleason_inner_lift

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace ComplexConjugate
open Gleason
variable {p v w : EuclideanSpace ℝ (Fin 3)}
namespace Gleason
theorem _root_.solution (hp : ‖p‖ = 1) (hv : ⟪p, v⟫_ℝ = 0) (hv0 : v ≠ 0) : lift p v ≠ p := by
  intro h
  have h1 : ⟪p, lift p v⟫_ℝ = 1 := by rw [h, real_inner_self_eq_norm_sq, hp]; norm_num
  rw [inner_lift hp hv, inv_eq_one] at h1
  have h2 := norm_sq_add_of_inner_zero hp hv
  rw [h1] at h2
  have : ‖v‖ ^ 2 = 0 := by linarith
  exact hv0 (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this))
end Gleason
