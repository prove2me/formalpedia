-- Prove2me | solution 1 for preimage_add_ball_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:32:09.955008+00:00
-- url     : https://prove2.me/submissions/c3460a6a-88b9-4b37-8fc9-d064fb50cfbf

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (c : ℂ) (δ : ℝ) : (fun z => c + z) ⁻¹' ball c δ = ball 0 δ := by
  ext z; simp [dist_eq_norm]
