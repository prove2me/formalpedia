-- Prove2me | solution 1 for RefractedLevy2010.Bridges.creepingZeroThresholdShifted
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:09:08.685403+00:00
-- url     : https://prove2.me/submissions/ed235c20-ab22-49c9-9686-495eb8ac1127

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_fa.hex_e6.Thm_AvramDividend_Classical_gaussian_esscher_C1_derivative_resolvent_of_positive_sigma
import Theorems.hex_c4.hex_1b.Thm_AvramDividend_Classical_gaussian_scale_C2_of_esscher_C1_resolvent
import Theorems.hex_fa.hex_33.Thm_AvramDividend_Classical_scaleFunction_contDiff_one_of_unbounded_variation
import Theorems.hex_bc.hex_1c.Thm_RefractedLevy2010_scalePair
import Theorems.hex_0f.hex_a2.Thm_RefractedLevy2010_Bridges_bvScaleInteriorLipschitz
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape
import Theorems.hex_ee.hex_7e.Thm_RefractedLevy2010_Bridges_zeroThresholdScaleReadback
import Theorems.hex_80.hex_16.Thm_RefractedLevy2010_Bridges_zeroThresholdJumpHazard
import Theorems.hex_aa.hex_10.Thm_RefractedLevy2010_Bridges_rootTiltScalesAndTails
import Theorems.hex_f6.hex_6f.Thm_RefractedLevy2010_Bridges_scalePairRootDomains
import Theorems.hex_e0.hex_d6.Thm_RefractedLevy2010_Bridges_scaleAbsolutelyContinuous
import Theorems.hex_64.hex_c2.Thm_RefractedLevy2010_Bridges_scaleOriginExactWithoutStanding
import Theorems.hex_72.hex_3c.Thm_RefractedLevy2010_Bridges_scaleDerivativeTailFormula
import Theorems.hex_aa.hex_98.Thm_RefractedLevy2010_Bridges_shiftedScaleDerivativeConvolution
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 750000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (δ x q r : ℝ) (hδ : Standing X δ) (hx : 0<x) (hq : 0<q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ=>X.ψ θ-δ*θ) q V)
    (hr : IsRoot (fun θ=>X.ψ θ-δ*θ) q r)
    (hDn : ∀ᵐ y ∂(volume : Measure ℝ),0≤downDensity W V δ 0 r x y) :
    z W V q δ 0 x - q*tailLaplace W r 0/tailLaplace (deriv W) r 0*w W V δ 0 x 0 -
      (∫⁻ y,ENNReal.ofReal (downDensity W V δ 0 r x y)*X.ν (Iio 0 ∩ {z | y+z<0})).toReal =
      X.σ^2/2*(deriv V x-r*V x) := by
  classical
  obtain ⟨W',V',p,r',hW',hV',hp,hr',_⟩ := RefractedLevy2010.scalePair X δ hδ q hq.le
  obtain ⟨hp₀,hpr,_,_,_,hDen,_⟩ := Bridges.rootTiltScalesAndTails X δ 0 q hδ le_rfl hq W V hW hV p r hp hr
  have hr₀ := hp₀.trans hpr
  obtain ⟨_,hDomain,_⟩ := Bridges.scalePairRootDomains X δ q hδ hq.le
  have hrPhi : Phi (fun θ=>X.ψ θ-δ*θ) q = r := hr.csSup_eq
  have hX : ¬(X.BoundedVariation ∧ X.drift≤0) := fun h => (hδ.1.trans (hδ.2 h.1)).not_ge h.2
  have hR : X.ψ r-q=δ*r := by have H := hr.1.2; change X.ψ r-δ*r=q at H; linarith
  obtain ⟨hWm,hWmon,hWn⟩ := Bridges.classicalScaleGlobalShape W hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1
  obtain ⟨hVm,hVmon,hVn⟩ := Bridges.classicalScaleGlobalShape V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1
  obtain ⟨Y,_,hσY,hνY,hψY,hdY⟩ := Bridges.subtractDeterministicDrift X δ
  have hY : ¬(Y.BoundedVariation ∧ Y.drift≤0) := fun h => by
    have hBV : X.BoundedVariation := by simpa only [SpectrallyNegativeLevy.BoundedVariation,hσY,hνY] using h.1
    have hh : 0<Y.drift := by rw [hdY]; exact sub_pos.mpr (hδ.2 hBV)
    exact hh.not_ge h.2
  have hVY : IsScaleFunction Y q V := by
    refine ⟨hV.1,hV.2.1,hV.2.2.1,hV.2.2.2.1,?_⟩
    intro θ hθ H
    simpa only [hψY,neg_mul] using hV.2.2.2.2 θ hθ (by simpa only [hψY] using H)
  have hWc := Bridges.scaleAbsolutelyContinuous X hX q hq.le W hW
  have hVc := Bridges.scaleAbsolutelyContinuous Y hY q hq.le V hVY
  have hConv := Bridges.shiftedScaleDerivativeConvolution X δ q hδ hq.le W V hW hV
    (fun t ht=>by
      have H := (hVc 0 t le_rfl ht).intervalIntegrable_deriv
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at H
      exact H) hVmon (fun θ hθ hqθ => by
      have hh : IntegrableOn (fun z=>Real.exp (-θ*z)*V z) (Ioi 0) :=
        (hV.2.2.2.2 θ hθ.le hqθ).1
      simpa only [mul_zero,Real.exp_zero,one_mul] using
        Bridges.scaleDerivativeTailFormula Y hY q hq.le V hVY 0 θ le_rfl hθ hh)

  have hRay (θ : ℝ) (ht : r<θ) : q<Y.ψ θ := by
    rw [hψY]
    exact (hDomain.2 θ (hr₀.trans ht).le).1 (hrPhi.symm ▸ ht)
  have hLip (a d : ℝ) (ha : 0<a) (had : a≤d) : ∃ K : ℝ≥0,LipschitzOnWith K V (Icc a d) := by
    by_cases hBV : Y.BoundedVariation
    · exact Bridges.bvScaleInteriorLipschitz Y hBV
        (lt_of_not_ge (fun h=>hY ⟨hBV,h⟩)) q hq.le V hVY a d ha had
    · have H := (scaleFunction_contDiff_one_of_unbounded_variation Y q V hVY hBV).mono
        (show Icc a d ⊆ Ioi (0:ℝ) from fun z hz=>ha.trans_le hz.1)
      exact H.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  have hrY : Y.ψ r=q := by rw [hψY]; exact hr.1.2
  have hCd : ContinuousOn (fun x=>(Y.σ^2/2)*deriv V x) (Ioi 0) := by
    by_cases H : Y.σ=0
    · simp [H,continuousOn_const]
    · have hσ : 0<Y.σ := lt_of_le_of_ne Y.σ_nonneg (Ne.symm H)
      let S (z : ℝ) := Real.exp (-(r*z))*V z
      obtain ⟨m,β,K,g,hm,hK,hg,hgC,hSe,hge⟩ :=
        gaussian_esscher_C1_derivative_resolvent_of_positive_sigma Y q hq V hVY hσ r hr₀ hrY S (fun _ _=>rfl)
      have hc := gaussian_scale_C2_of_esscher_C1_resolvent Y q hq V hVY hσ r hr₀ S
        (fun _ _=>rfl) m β K g hm hK hg hgC hSe hge
      exact continuousOn_const.mul (hc.deriv_of_isOpen (m := 1) isOpen_Ioi (by decide)).continuousOn
  have h₀ : (Y.σ^2/2)*V 0=0 := by
    by_cases H : Y.σ=0
    · simp [H]
    · have h0 := Bridges.scaleOriginExactWithoutStanding Y hY q hq.le V hVY
      rw [if_neg (fun h=>H h.1)] at h0
      simp [h0]
  obtain ⟨hz,hC,hw,hL⟩ := Bridges.zeroThresholdScaleReadback X δ q r x hδ hq.le hr₀ hx hR W V hW hV
    (hWc 0 x le_rfl hx.le) (hVc 0 x le_rfl hx.le) (hConv x hx)
  have hw' : w W V δ 0 x 0/tailLaplace (deriv W) r 0=δ*V x := by
    apply (div_eq_iff hDen.ne').2
    have hδ' := hδ.1.ne'
    rw [hw,hC]
    field_simp
  let D := downDensity W V δ 0 r x
  have hD0 (y : ℝ) (hy : y<0) : D y=0 := by simp [D,downDensity,not_le.mpr hy]
  have hD (y : ℝ) (hy : 0<y) : D y=Real.exp (-r*y)*V x-V (x-y) := by
    rw [show D y=downDensity W V δ 0 r x y from rfl,downDensity,if_pos hy.le,if_pos hy.le,hw',
      kernel,if_pos hy.le]
    have hδ' := hδ.1.ne'
    field_simp
  have hE := Bridges.zeroThresholdJumpHazard Y hY q r r x hq.le hr₀ hx hrY hRay V D hVY
    hLip hCd h₀ hD0 hDn hD
  rw [hνY,hσY] at hE
  change Z V q x-q/r*V x-
    (∫⁻ y,ENNReal.ofReal (downDensity W V δ 0 r x y)*X.ν (Iio 0 ∩ {z | y+z<0})).toReal=_ at hE
  rw [hz,hL]
  have hAlg : q*(δ*r)⁻¹/tailLaplace (deriv W) r 0*w W V δ 0 x 0=q/r*V x := by
    calc
      _ = q*(δ*r)⁻¹*(w W V δ 0 x 0/tailLaplace (deriv W) r 0) := by ring
      _ = _ := by rw [hw']; have hδ' := hδ.1.ne'; field_simp
  rwa [hAlg]
