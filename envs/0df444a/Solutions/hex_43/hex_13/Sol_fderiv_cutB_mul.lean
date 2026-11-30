-- Prove2me | solution 1 for fderiv_cutB_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:16:28.768174+00:00
-- url     : https://prove2.me/submissions/39e9bed2-7571-438d-9e4c-2b714652e585

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_6c.hex_d6.Thm_DiskNice_contDiffAt
public import Theorems.hex_36.hex_1a.Thm_IsHelmholtzOn_hasFDerivAt
public import Theorems.hex_25.hex_26.Thm_contDiff_cutB


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution {w : ℂ → ℝ} (hw : DiskNice w) {t : ℝ} {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    fderiv ℝ (fun x => cutB t x * w x) z = cutB t z • fderiv ℝ w z + w z • fderiv ℝ (cutB t) z := by
  have h1 := ((contDiff_cutB t).differentiable (by simp) z).hasFDerivAt
  have h2 := ((hw.contDiffAt hz).differentiableAt (by norm_num)).hasFDerivAt
  exact (h1.mul h2).fderiv
