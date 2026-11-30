-- Prove2me | solution 1 for norm_inv_two_pi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:36:22.125451+00:00
-- url     : https://prove2.me/submissions/35ec6b30-49e2-43a0-9f5b-65024d55642e

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution : ‖(2 * π : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
  rw [norm_inv]
  congr 1
  rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity)]
