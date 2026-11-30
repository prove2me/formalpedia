-- Prove2me | solution 1 for pwL_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:35:09.971386+00:00
-- url     : https://prove2.me/submissions/a201622a-79b1-4cc6-9c16-d89b5a00281d

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (ξ z : ℂ) : pwL ξ z = (-(2 * π) : ℂ) * I * (⟪ξ, z⟫_ℝ : ℂ) := by
  simp [pwL]
