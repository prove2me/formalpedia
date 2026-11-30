-- Prove2me | solution 1 for norm_projE0_le
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:25:49.160127+00:00
-- url     : https://prove2.me/submissions/23db7810-9e32-45a6-ad59-e5739c7aadbd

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

theorem solution : ‖projE0‖ ≤ 1 := by
  have he : ‖e0‖ = 1 := by simp [e0, lp.norm_single]
  rw [projE0, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, he, one_mul]
