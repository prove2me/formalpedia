-- Prove2me | solution 1 for angCoeff_hasDerivAt_ann
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:43:56.33937+00:00
-- url     : https://prove2.me/submissions/b2653b61-5554-4737-89f6-c7427dedc280

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_84.hex_46.Thm_continuous_polar
public import Theorems.hex_04.hex_02.Thm_hasDerivAt_intervalIntegral_param
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_9a.hex_90.Thm_hasDerivAt_ofReal_mul
public import Theorems.hex_66.hex_3d.Thm_polar_mem_annulus
public import Theorems.hex_60.hex_14.Thm_ann_hasFDerivAt
public import Theorems.hex_8a.hex_2b.Thm_ann_continuousOn_fderiv
public import Theorems.hex_65.hex_e4.Thm_polar_mapsTo_ann
public import Theorems.hex_5c.hex_6f.Thm_continuous_polar_comp_ann

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k a b : ℝ} {ψ : ℂ → ℂ}
theorem _root_.solution (hψ : IsHelmholtzOn k ψ (annulus a b)) (n : ℤ) {ρ : ℝ}
    (ha : 0 ≤ a) (hρ : ρ ∈ Ioo a b) : HasDerivAt (angCoeff ψ n) (angCoeffD ψ n ρ) ρ := by
  set δ := min (ρ - a) (b - ρ) / 2 with hδ
  have hδ0 : 0 < δ := by have := lt_min (sub_pos.2 hρ.1) (sub_pos.2 hρ.2); positivity
  have h0 : a < ρ - δ := by have := min_le_left (ρ - a) (b - ρ); linarith
  have h1 : ρ + δ < b := by have := min_le_right (ρ - a) (b - ρ); linarith
  have habs : ∀ ρ' ∈ Ioo (ρ - δ) (ρ + δ), |ρ'| ∈ Ioo a b := fun ρ' h' => by
    rw [abs_of_pos (by linarith [h'.1])]; exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
  refine HasDerivAt.const_mul _ (hasDerivAt_intervalIntegral_param
    (G := fun ρ θ => cexp (-(n * θ * I)) * ψ (ρ * cexp (θ * I)))
    (G' := fun ρ θ => cexp (-(n * θ * I)) * fderiv ℝ ψ (ρ * cexp (θ * I)) (cexp (θ * I))) hδ0
    (fun ρ' h' => (by fun_prop : Continuous fun θ : ℝ => cexp (-(n * θ * I))).mul
      (continuous_polar_comp_ann hψ (habs ρ' h'))) ?_ ?_)
  · refine ContinuousOn.mul (by fun_prop) ?_
    exact ((ann_continuousOn_fderiv hψ).comp continuous_polar.continuousOn (polar_mapsTo_ann ha h0 h1)).clm_apply
      (by fun_prop)
  · intro ρ' h' θ
    have hz := polar_mem_annulus θ (habs ρ' h')
    exact (((ann_hasFDerivAt hψ) hz).comp_hasDerivAt ρ' (hasDerivAt_ofReal_mul _ ρ')).const_mul _
