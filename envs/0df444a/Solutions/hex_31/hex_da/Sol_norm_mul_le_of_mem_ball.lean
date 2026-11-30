-- Prove2me | solution 1 for norm_mul_le_of_mem_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:40:42.139145+00:00
-- url     : https://prove2.me/submissions/c637b282-835d-4dd2-85fe-5fb0e5b4f0bd

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
variable {G : ℂ → ℝ} {a : ℂ → ℂ} {A r : ℝ} {c : ℂ}
theorem _root_.solution (hA : ∀ η, ‖a η‖ ≤ A) {x : ℂ} (hx : x ∈ ball c r)
    (η : ℂ) : ‖(x - c) * a η‖ ≤ r * A := by
  rw [norm_mul]
  have : ‖x - c‖ ≤ r := (mem_ball_iff_norm.1 hx).le
  exact mul_le_mul this (hA η) (norm_nonneg _) ((norm_nonneg _).trans this)
