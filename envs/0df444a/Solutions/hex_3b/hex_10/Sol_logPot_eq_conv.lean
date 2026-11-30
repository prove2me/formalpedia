-- Prove2me | solution 1 for logPot_eq_conv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:03:08.359313+00:00
-- url     : https://prove2.me/submissions/31dc035e-1e4a-49e0-9c28-230e0cdc96d7

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
theorem _root_.solution (f : ℂ → ℝ) (w : ℂ) :
    logPot f w = ∫ y, Real.log ‖y‖ * f (w - y) := by
  unfold logPot
  have := integral_sub_left_eq_self (fun η => Real.log ‖w - η‖ * f η)
    (μ := (volume : Measure ℂ)) w
  rw [← this]
  simp
