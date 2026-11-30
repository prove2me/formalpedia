-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalCuspCoordinate_eventually_mobius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T22:47:21.296454+00:00
-- url     : https://prove2.me/submissions/9ad93c0e-666d-4965-a4b0-abb0018aba34

import Definitions.hex_f6.hex_e4.Def_QEC_Coding_ExpanderCodes_LPSOriginalFilledCusps
import Definitions.hex_c6.hex_4e.Def_QEC_Coding_ExpanderCodes_LPSCuspDifferentialCharts
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Definitions.hex_d1.hex_a2.Def_QEC_Coding_ExpanderCodes_LPSOriginalCuspAnalytic
import Theorems.hex_7e.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiFourSquareSeries_zero
import Theorems.hex_69.hex_b7.Thm_QEC_Coding_TannerLiftedProduct_coeff_lpsTraceThetaSeries
import Theorems.hex_14.hex_6c.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_one
import Theorems.hex_e1.hex_35.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero
import Theorems.hex_ad.hex_30.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_even
import Theorems.hex_2b.hex_a6.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_odd
import Theorems.hex_cf.hex_af.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_one
import Theorems.hex_e6.hex_55.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_zero
import Theorems.hex_60.hex_0d.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalFilledCuspPartialEquiv_projection
import Theorems.hex_9e.hex_94.Thm_QEC_Coding_TannerLiftedProduct_lpsQuadraticE2TwistModularForm_apply
import Theorems.hex_b9.hex_d8.Thm_QEC_Coding_TannerLiftedProduct_lpsResiduePrimeAt_q
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiFourSquareSeries_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_lpsTraceThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_eval_one
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_eval_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_eval_zero_even
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_eval_zero_odd
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_one
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsQuadraticE2TwistModularForm_apply
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsResiduePrimeAt_q



set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex Filter Topology
open scoped MatrixGroups UpperHalfPlane ModularForm Manifold ContDiff Pointwise Modular
noncomputable section
open scoped Classical
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution (N : ℕ) [NeZero N]
    (ρ : SL(2,ℤ)) (τ : ℍ)
    (hx : Sum.inl (Quotient.mk (MulAction.orbitRel
      (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ℍ) τ) ∈
        lpsOriginalFilledCuspSource N ρ) :
    ∃ g : GL (Fin 2) ℝ, g.val.det=1 ∧
      (fun z : ℂ => lpsOriginalFilledCuspPartialEquiv N ρ
        (Sum.inl (Quotient.mk (MulAction.orbitRel
          (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ℍ)
          (UpperHalfPlane.ofComplex z)))) =ᶠ[𝓝 (τ:ℂ)]
      (fun z : ℂ => Function.Periodic.qParam (lpsOriginalCuspGroup N ρ).strictWidthInfty
        ((g • UpperHalfPlane.ofComplex z : ℍ) : ℂ)) := by
  let π : ℍ → MulAction.orbitRel.Quotient
    (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ℍ := Quotient.mk _
  change π τ∈Set.range (lpsOriginalCuspProjection N ρ) at hx
  obtain ⟨σ,hσ⟩ := hx
  have ho := Quotient.eq.mp hσ
  rw [MulAction.orbitRel_apply,MulAction.mem_orbit_iff] at ho
  obtain ⟨γ,hγ⟩ := ho
  let r := Matrix.SpecialLinearGroup.mapGL ℝ ρ
  let g := r⁻¹*γ.val
  have hστ : g • τ=σ.val := by
    dsimp only [g]
    rw [mul_smul]
    change γ.val • τ=r • σ.val at hγ
    rw [hγ]
    exact inv_smul_smul r σ.val
  have hγd : γ.val.val.det=1 := by
    obtain ⟨δ,hδ,he⟩ := γ.property
    rw [←he]
    simp only [←Matrix.GeneralLinearGroup.val_det_apply, Matrix.SpecialLinearGroup.det_mapGL, Units.val_one]
  have hd : g.val.det=1 := by
    change ((r⁻¹*γ.val).val).det=1
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, Matrix.GeneralLinearGroup.coe_inv, Matrix.det_nonsing_inv]
    have hr : r.val.det=1 := by
      simp only [r,←Matrix.GeneralLinearGroup.val_det_apply,Matrix.SpecialLinearGroup.det_mapGL,Units.val_one]
    simp only [hr,hγd,Ring.inverse_one,mul_one]
  have hu : ContinuousAt (fun z : ℂ => g • UpperHalfPlane.ofComplex z) (τ:ℂ) :=
    (continuous_const_smul g).continuousAt.comp
      (UpperHalfPlane.contMDiffAt_ofComplex (n:=ω) τ.im_pos).continuousAt
  have hnear : ∀ᶠ z in 𝓝 (τ:ℂ), 1<(g • UpperHalfPlane.ofComplex z).im := by
    apply (UpperHalfPlane.continuous_im.continuousAt.comp hu)
    change Set.Ioi 1∈𝓝 ((g • UpperHalfPlane.ofComplex (τ:ℂ)).im)
    rw [UpperHalfPlane.ofComplex_apply,hστ]
    exact isOpen_Ioi.mem_nhds σ.property
  refine ⟨g,hd,?_⟩
  filter_upwards [hnear] with z hz
  let σz : {σ : ℍ // 1<σ.im} := ⟨g • UpperHalfPlane.ofComplex z,hz⟩
  have hp : lpsOriginalCuspProjection N ρ σz=π (UpperHalfPlane.ofComplex z) := by
    change π (r • (g • UpperHalfPlane.ofComplex z))=π (UpperHalfPlane.ofComplex z)
    have hr : r*g=γ.val := by dsimp only [g];group
    rw [←mul_smul,hr]
    apply Quotient.sound
    exact ⟨γ,rfl⟩
  have hf := lpsOriginalFilledCuspPartialEquiv_projection N ρ σz
  rw [hp] at hf
  exact hf
end QEC.Coding.TannerLiftedProduct
