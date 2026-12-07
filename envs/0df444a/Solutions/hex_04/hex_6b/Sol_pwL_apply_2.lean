-- Prove2me | solution 2 for pwL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:44:28.983823+00:00
-- url     : https://prove2.me/submissions/34d5d560-a990-42cb-b2ff-863cd897a130

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem solution (ξ z : ℂ) : pwL ξ z = (-(2 * π) : ℂ) * I * (⟪ξ, z⟫_ℝ : ℂ) := by 
  rfl
