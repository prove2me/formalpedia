-- Prove2me | solution 1 for volume_real_closedBall_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:11:15.495296+00:00
-- url     : https://prove2.me/submissions/4ea2cacd-2622-406f-a838-359ee88c5227

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {s : ℝ} (hs : 0 ≤ s) :
    volume.real (closedBall (0 : ℂ) s) = π * s ^ 2 := by
  simp [Measure.real, Complex.volume_closedBall, ENNReal.toReal_ofReal hs, mul_comm]
