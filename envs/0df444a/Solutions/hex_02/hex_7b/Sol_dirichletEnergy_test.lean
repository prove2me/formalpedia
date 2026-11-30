-- Prove2me | solution 1 for dirichletEnergy_test
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:47:04.837297+00:00
-- url     : https://prove2.me/submissions/4ce5824d-95b2-4dc8-a841-eca3145c3d23

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_ae.hex_ef.Thm_DiskNice_continuousOn
public import Theorems.hex_c9.hex_eb.Thm_DiskNice_integrableOn_ball_of_continuousOn
public import Theorems.hex_22.hex_1a.Thm_lintegral_ofReal_ball
public import Theorems.hex_99.hex_e4.Thm_P2M_enorm_sq_eq_ofReal__b0c36de69ca4

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution {ψ : ℂ → ℝ} (hψ : ψ ∈ testFunctions (ball (0 : ℂ) 1)) :
    dirichletEnergy ψ = ENNReal.ofReal (∫ x in ball (0 : ℂ) 1, ‖fderiv ℝ ψ x‖ ^ 2) := by
  unfold dirichletEnergy
  simp_rw [enorm_sq_eq_ofReal']
  have hc : Continuous (fun x => ‖fderiv ℝ ψ x‖ ^ 2) :=
    ((hψ.1.continuous_fderiv (by simp)).norm).pow 2
  refine lintegral_ofReal_ball (fun z => sq_nonneg _)
    (DiskNice.integrableOn_ball_of_continuousOn hc.continuousOn) fun z hz => ?_
  have : fderiv ℝ ψ z = 0 := by
    by_contra h
    exact hz (hψ.2.2 (support_fderiv_subset ℝ h))
  simp [this]
