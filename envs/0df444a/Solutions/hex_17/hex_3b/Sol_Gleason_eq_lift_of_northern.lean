-- Prove2me | solution 1 for Gleason.eq_lift_of_northern
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:27:42.233269+00:00
-- url     : https://prove2.me/submissions/92bed4d7-cde3-4eb1-9c48-65551369da88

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
theorem _root_.solution (hp : ‖p‖ = 1) {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1)
    (hps : 0 < ⟪p, s⟫_ℝ) :
    ⟪p, (⟪p, s⟫_ℝ)⁻¹ • s - p⟫_ℝ = 0 ∧ s = lift p ((⟪p, s⟫_ℝ)⁻¹ • s - p) := by
  have h1 : ⟪p, (⟪p, s⟫_ℝ)⁻¹ • s - p⟫_ℝ = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hp,
      inv_mul_cancel₀ hps.ne']
    ring
  refine ⟨h1, ?_⟩
  have h2 : p + ((⟪p, s⟫_ℝ)⁻¹ • s - p) = (⟪p, s⟫_ℝ)⁻¹ • s := by abel
  rw [lift, h2, norm_smul, hs, mul_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hps), inv_inv,
    smul_smul, mul_inv_cancel₀ hps.ne', one_smul]
end Gleason
