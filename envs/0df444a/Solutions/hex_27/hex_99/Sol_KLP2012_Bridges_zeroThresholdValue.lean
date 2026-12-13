-- Prove2me | solution 1 for KLP2012.Bridges.zeroThresholdValue
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:35:30.365939+00:00
-- url     : https://prove2.me/submissions/d00f1ea2-1330-42fc-b66d-58f4fb9fad1e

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
import Theorems.hex_aa.hex_10.Thm_RefractedLevy2010_Bridges_rootTiltScalesAndTails
import Theorems.hex_f6.hex_6f.Thm_RefractedLevy2010_Bridges_scalePairRootDomains
import Theorems.hex_e0.hex_d6.Thm_RefractedLevy2010_Bridges_scaleAbsolutelyContinuous
import Theorems.hex_64.hex_c2.Thm_RefractedLevy2010_Bridges_scaleOriginExactWithoutStanding
import Theorems.hex_72.hex_3c.Thm_RefractedLevy2010_Bridges_scaleDerivativeTailFormula
import Theorems.hex_aa.hex_98.Thm_RefractedLevy2010_Bridges_shiftedScaleDerivativeConvolution
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift

import Definitions.hex_c3.hex_38.Def_KLP2012_Model

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 750000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ x q r : ℝ) (hδ : RefractedLevy2010.Standing X δ) (hx : 0<x) (hq : 0<q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : RefractedLevy2010.IsScale (fun θ=>X.ψ θ-δ*θ) q V)
    (hr : RefractedLevy2010.IsRoot (fun θ=>X.ψ θ-δ*θ) q r) :
    KLP2012.refractionValue V W q δ r 0 x= -δ*(∫ y in (0:ℝ)..x,V y)+δ/r*V x := by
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


  obtain ⟨_,hC,hw,_⟩ := Bridges.zeroThresholdScaleReadback X δ q r x hδ hq.le hr₀ hx hR W V hW hV
    (hWc 0 x le_rfl hx.le) (hVc 0 x le_rfl hx.le) (hConv x hx)
  have hw' : w W V δ 0 x 0/tailLaplace (deriv W) r 0=δ*V x := by
    apply (div_eq_iff hDen.ne').2
    have hδ' := hδ.1.ne'
    rw [hw,hC]
    field_simp
  unfold KLP2012.refractionValue KLP2012.hFunction
  rw [sub_zero,mul_zero,Real.exp_zero,mul_one]
  rw [show W x+δ*(∫ y in (0:ℝ)..x,V (x-y)*deriv W y)=w W V δ 0 x 0 by simp only [w,sub_zero]]
  change -δ*(∫ y in (0:ℝ)..x,V y)+w W V δ 0 x 0/(r*tailLaplace (deriv W) r 0)=_
  rw [show w W V δ 0 x 0/(r*tailLaplace (deriv W) r 0)=
    (w W V δ 0 x 0/tailLaplace (deriv W) r 0)/r from by ring,hw']
  ring
