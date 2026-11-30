-- Prove2me | solution 1 for norm_toLp_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:08:51.948904+00:00
-- url     : https://prove2.me/submissions/ae401022-2b7f-4421-b6cb-01ecb358a383

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_c6.hex_3c.Thm_integral_sq_toLp

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution {f : ℂ → ℝ} (hf : MemLp f 2 (volume.restrict (ball (0 : ℂ) 1))) : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂(volume.restrict (ball (0 : ℂ) 1)) := by
  rw [norm_Lp_sq_eq, integral_sq_toLp]
