-- Prove2me | solution 1 for fderiv_fderiv_apply_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:45:05.697687+00:00
-- url     : https://prove2.me/submissions/fc985012-bf2d-4c01-8c51-210f0efb03ed

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Manifold ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f) (x v : ℂ) :
    fderiv ℝ (fderiv ℝ f) x v v = fderiv ℝ (fun y => fderiv ℝ f y v) x v := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [fderiv_clm_apply (hd x) (differentiableAt_const v)]
  simp
