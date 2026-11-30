-- Prove2me | solution 2 for lipschitzWith_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:46:27.484142+00:00
-- url     : https://prove2.me/submissions/ae272a22-bffc-4d29-b1d1-b90d551b788e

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
theorem _root_.solution {M : ℝ} {c : 𝔸} (hc : ‖c‖ ≤ M) :
    LipschitzWith M.toNNReal (fun x : 𝔸 => c * x) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub, Real.coe_toNNReal']
  calc ‖c * (x - y)‖ ≤ ‖c‖ * ‖x - y‖ := norm_mul_le _ _
    _ ≤ max M 0 * ‖x - y‖ := by gcongr; exact hc.trans (le_max_left _ _)
