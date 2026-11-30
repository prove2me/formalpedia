-- Prove2me | solution 1 for cutB_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:35:52.83913+00:00
-- url     : https://prove2.me/submissions/1e89fb29-79b1-4a3a-8a5d-db51da66a6ae

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {t : ℝ} (ht : 0 < t) {z : ℂ} (h : 1 - ‖z‖ ^ 2 ≤ t) : cutB t z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_one ht]; exact h)
