-- Prove2me | solution 1 for greenOp_eig_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:21.677043+00:00
-- url     : https://prove2.me/submissions/bf617758-ab61-425a-93a1-d97afe7fe950

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_e5.hex_fa.Thm_greenOp_apply


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
variable {R0 : ℝ} {G : ℂ → ℂ}
theorem _root_.solution (hw : WeightOK a A) {f : Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1))} {μ : ℝ}
    (hT : greenOp hw.meas hw.bound f = μ • f) :
    ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) 1)), a z * greenPotD (fun η => a η * f η) z = μ * f z := by
  filter_upwards [greenOp_apply hw.meas hw.bound f, Lp.coeFn_smul μ f] with z h1 h2
  rw [← hT] at h2
  have : greenOpFun a f z = (μ • ⇑f) z := h1.symm.trans h2
  simpa [greenOpFun] using this
