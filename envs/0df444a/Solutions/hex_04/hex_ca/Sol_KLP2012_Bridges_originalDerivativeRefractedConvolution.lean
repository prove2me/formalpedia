-- Prove2me | solution 1 for KLP2012.Bridges.originalDerivativeRefractedConvolution
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:13:26.382346+00:00
-- url     : https://prove2.me/submissions/216e6025-3779-49a4-91b7-2ccdf0e1e513

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_e5.hex_43.Thm_AvramDividend_Classical_positive_causal_convolution_laplace_integrable
import Theorems.hex_54.hex_73.Thm_AvramDividend_Classical_positive_causal_convolution_laplace_product
import Theorems.hex_83.hex_29.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq_signed
import Theorems.hex_1a.hex_1d.Thm_RefractedLevy2010_Bridges_localCausalConvolutionContinuous
import Theorems.hex_d6.hex_51.Thm_RefractedLevy2010_Bridges_shiftedExponentCommonTail

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ q : ℝ) (hδ : Standing X δ) (hq : 0≤q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (hDv : ∀ a,0≤a → IntegrableOn (deriv W) (Ioc 0 a))
    (hVn : Monotone W)
    (hT : ∀ θ>0,q<X.ψ θ →
      IntegrableOn (fun x => Real.exp (-θ*x)*deriv W x) (Ioi 0) ∧
      tailLaplace (deriv W) θ 0=θ*tailLaplace W θ 0-W 0) :
    ∀ x>0, V x = W x+δ*(W 0*V x+(∫ z in (0:ℝ)..x,deriv W z*V (x-z))) := by
  let D := deriv W
  let F (x : ℝ) := δ*(W 0*V x+∫ z in Ioi (0:ℝ),D z*V (x-z))
  let G (x : ℝ) := V x-W x
  have hWn (x : ℝ) : 0≤V x := by
    by_cases h : 0≤x
    · exact hV.2.1 x h
    · simp [hV.1 x (lt_of_not_ge h)]
  have hDn (x : ℝ) : 0≤D x := hVn.deriv_nonneg
  obtain ⟨hI,hC⟩ := Bridges.localCausalConvolutionContinuous D V (measurable_deriv W) hDn hDv
    hV.2.2.1 hV.1 hV.2.2.2.1 hWn
  have hFc : ContinuousOn F (Ioi 0) := continuousOn_const.mul
    ((continuousOn_const.mul (hV.2.2.1.mono Ioi_subset_Ici_self)).add hC.continuousOn)
  have hGc : ContinuousOn G (Ioi 0) := (hV.2.2.1.sub hW.2.2.1).mono Ioi_subset_Ici_self
  have hCut (x : ℝ) (hx : 0<x) : (∫ z in Ioi (0:ℝ),D z*V (x-z))=
      ∫ z in (0:ℝ)..x,D z*V (x-z) := by
    rw [intervalIntegral.integral_of_le hx.le]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    intro s hs
    have hxs : x < s := lt_of_not_ge (fun H => hs.2 ⟨hs.1,H⟩)
    rw [hV.1 _ (sub_neg.mpr hxs),mul_zero]
  obtain ⟨β,hβ,hTail⟩ := Bridges.shiftedExponentCommonTail X δ q hδ hq
  have H := continuousOn_Ioi_eq_of_laplace_eq_signed F G β hFc hGc
  have hEq : ∀ x>0,F x=G x := H (by
    intro θ hθ
    have hp : 0<θ := zero_lt_one.trans_le (hβ.trans hθ.le)
    obtain ⟨hVi,hWi⟩ := hTail θ hθ.le
    obtain ⟨hD_i,hD_L⟩ := hT θ hp hWi
    obtain ⟨hV_i,hV_L⟩ := hV.2.2.2.2 θ hp.le hVi
    obtain ⟨hW_i,hW_L⟩ := hW.2.2.2.2 θ hp.le hWi
    have hCo := positive_causal_convolution_laplace_integrable D V θ
      (by simpa only [D,neg_mul] using hD_i) (by simpa only [neg_mul] using hV_i)
    have hCo' : IntegrableOn (fun x => Real.exp (-θ*x)*(∫ z in Ioi (0:ℝ),D z*V (x-z))) (Ioi 0) := by
      apply hCo.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with x hx
      rw [hCut x hx,intervalIntegral.integral_of_le (mem_Ioi.mp hx).le,neg_mul]
    have hVD : IntegrableOn (fun x => Real.exp (-θ*x)*V x) (Ioi 0) := by simpa only [neg_mul] using hV_i
    have hWD : IntegrableOn (fun x => Real.exp (-θ*x)*W x) (Ioi 0) := by simpa only [neg_mul] using hW_i
    have hFForm (x : ℝ) : Real.exp (-θ*x)*F x =
        δ*(W 0*(Real.exp (-θ*x)*V x)+Real.exp (-θ*x)*(∫ z in Ioi (0:ℝ),D z*V (x-z))) := by dsimp [F]; ring
    refine ⟨?_,?_,?_⟩
    · simp_rw [hFForm]
      exact ((hVD.const_mul (W 0)).add hCo').const_mul δ
    · simp only [G,mul_sub]
      exact hVD.sub hWD
    · simp_rw [hFForm,G,mul_sub]
      rw [integral_const_mul,integral_add (hVD.const_mul (W 0)) hCo',integral_const_mul,integral_sub hVD hWD]
      have hCC := positive_causal_convolution_laplace_product D V θ
        (by simpa only [D,neg_mul] using hD_i) (by simpa only [neg_mul] using hV_i)
      have hcc : (∫ x in Ioi (0:ℝ),Real.exp (-θ*x)*(∫ z in Ioi (0:ℝ),D z*V (x-z)))=
          tailLaplace (deriv W) θ 0 * tailLaplace V θ 0 := by
        unfold tailLaplace
        rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x => Real.exp (-(θ*x))*
          (∫ z in Ioc (0:ℝ) x,D z*V (x-z))) (fun x hx => by
            rw [hCut _ hx,intervalIntegral.integral_of_le (mem_Ioi.mp hx).le,neg_mul])]
        simpa only [D,neg_mul] using hCC
      rw [hcc,hD_L]
      have hv : tailLaplace V θ 0=(X.ψ θ-δ*θ-q)⁻¹ := hV_L
      have hw : tailLaplace W θ 0=(X.ψ θ-q)⁻¹ := by simpa only [tailLaplace,neg_mul] using hW_L
      change δ*(W 0*tailLaplace V θ 0+(θ*tailLaplace W θ 0-W 0)*tailLaplace V θ 0)=
        tailLaplace V θ 0-tailLaplace W θ 0
      rw [hv,hw]
      field_simp [(sub_pos.mpr hVi).ne',(sub_pos.mpr hWi).ne']
      ring)
  intro x hx
  have h := hEq x hx
  dsimp only [F,G] at h
  rw [hCut x hx] at h
  linarith
