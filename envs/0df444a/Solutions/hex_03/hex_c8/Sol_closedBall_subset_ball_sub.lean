-- Prove2me | solution 1 for closedBall_subset_ball_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:09:03.506981+00:00
-- url     : https://prove2.me/submissions/07c9e70d-2dac-4c54-b1de-50c74017de66

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
theorem _root_.solution {ρ R : ℝ} {w : ℂ} (hw : ‖w‖ ≤ R) :
    closedBall (0 : ℂ) ρ ⊆ ball w (R + ρ + 1) := by
  intro η hη
  rw [mem_closedBall_zero_iff] at hη
  rw [mem_ball, dist_eq_norm]
  calc ‖η - w‖ ≤ ‖η‖ + ‖w‖ := norm_sub_le _ _
    _ < R + ρ + 1 := by linarith
