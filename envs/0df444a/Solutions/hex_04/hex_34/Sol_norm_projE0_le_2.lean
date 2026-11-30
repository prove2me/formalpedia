-- Prove2me | solution 2 for norm_projE0_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:51:47.669129+00:00
-- url     : https://prove2.me/submissions/2d6276ba-b5bd-4431-9a04-67e3c7e2b611

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution : ‖projE0‖ ≤ 1 := by
  have he : ‖e0‖ = 1 := by
    simp [e0, lp.norm_single]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  simp only [projE0, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul, he,
    mul_one, one_mul]
  simpa [he] using norm_inner_le_norm (𝕜 := ℂ) e0 x
