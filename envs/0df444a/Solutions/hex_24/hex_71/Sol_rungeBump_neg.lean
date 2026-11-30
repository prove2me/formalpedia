-- Prove2me | solution 1 for rungeBump_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:49:22.55446+00:00
-- url     : https://prove2.me/submissions/a6b106ef-5daf-47bb-9ce1-d169828d73eb

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (ρ1 : ℝ) (y : ℂ) : rungeBump ρ1 (-y) = rungeBump ρ1 y := by
  simp [rungeBump]
