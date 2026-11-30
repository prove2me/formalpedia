-- Prove2me | solution 1 for lipschitzWith_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T17:57:48.218161+00:00
-- url     : https://prove2.me/submissions/4f3181e2-515e-4d84-9753-734bbde3639d

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology intervalIntegral
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
variable [CompleteSpace 𝔸]
omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

theorem solution {M : ℝ} {c : 𝔸} (hc : ‖c‖ ≤ M) :
    LipschitzWith M.toNNReal (fun x : 𝔸 => c * x) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
  calc ‖c * (x - y)‖ ≤ ‖c‖ * ‖x - y‖ := norm_mul_le _ _
    _ ≤ (M.toNNReal : ℝ) * ‖x - y‖ := by gcongr; exact hc.trans (Real.le_coe_toNNReal M)
