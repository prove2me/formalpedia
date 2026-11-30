-- Prove2me | solution 1 for gradInner_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:38:15.841903+00:00
-- url     : https://prove2.me/submissions/c3cf5d2a-adba-4f0b-af9e-e497f6a5851a

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_14.hex_86.Thm_norm_clm_sq

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution (L : ℂ →L[ℝ] ℝ) : gradInner L L = ‖L‖ ^ 2 := by
  rw [norm_clm_sq]; unfold gradInner; ring
