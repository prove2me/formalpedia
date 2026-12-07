-- Prove2me | solution 2 for preimage_add_ball_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:57:52.034874+00:00
-- url     : https://prove2.me/submissions/12bf8e39-e700-44a1-957f-6a464616eb08

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem solution (c : ℂ) (δ : ℝ) : (fun z => c + z) ⁻¹' ball c δ = ball 0 δ := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
