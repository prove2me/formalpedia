-- Prove2me | solution 1 for continuous_rankOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:28:18.228019+00:00
-- url     : https://prove2.me/submissions/d2be8b89-4daf-4f84-a78e-4d1f1f9f4934

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution : Continuous rankOne := by
  unfold rankOne
  fun_prop
