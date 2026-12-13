-- Prove2me | solution 1 for RefractedLevy2010.Bridges.weightedTaylorJumpIntegralBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:06:06.768846+00:00
-- url     : https://prove2.me/submissions/9bbf53e3-1d9a-4d04-b7c6-93444077ccc4

import Mathlib
import Theorems.hex_aa.hex_c4.Thm_RefractedLevy2010_Bridges_slidingWindowLIntegralBound
import Theorems.hex_56.hex_e7.Thm_RefractedLevy2010_Bridges_taylorRemainderIntervalNorm

open MeasureTheory Set Filter RefractedLevy2010
open scoped ENNReal NNReal
noncomputable section

theorem solution (F : ℝ → ℝ) (hF : ContDiffOn ℝ 2 F (Ioi 0))
    (r b T ε : ℝ) (hr : 0≤r) (hb : ε<b) (hε : 0<ε)
    (ν : Measure ℝ) [SigmaFinite ν] (hFm : Measurable F) :
    let g (z : ℝ) := ENNReal.ofReal (Real.exp (-r*z)*|deriv (deriv F) z|)
    (∫⁻ x in Ioc b T,(∫⁻ y in Ioo (-ε) 0,ENNReal.ofReal
      (Real.exp (-r*x)*|F (x+y)-F x-deriv F x*y|) ∂ν)) ≤
      (∫⁻ y in Ioo (-ε) 0,ENNReal.ofReal (y^2) ∂ν)*(∫⁻ z in Ioc (b-ε) T,g z) := by
  intro g
  let μ := (volume : Measure ℝ).restrict (Ioc b T)
  let ρ := ν.restrict (Ioo (-ε) 0)
  let N (p : ℝ × ℝ) := ENNReal.ofReal (Real.exp (-r*p.1)*|F (p.1+p.2)-F p.1-deriv F p.1*p.2|)
  have hG : Measurable g := ((measurable_id.const_mul (-r)).exp.mul (measurable_deriv (deriv F)).abs).ennreal_ofReal
  have hN : Measurable N :=
    (((measurable_fst.const_mul (-r)).exp).mul
      (((hFm.comp (measurable_fst.add measurable_snd)).sub (hFm.comp measurable_fst)).sub
        (((measurable_deriv F).comp measurable_fst).mul measurable_snd)).abs).ennreal_ofReal
  have hFt : ContinuousOn (deriv (deriv F)) (Ioi 0) :=
    ((hF.deriv_of_isOpen (m := 1) isOpen_Ioi (by decide)).deriv_of_isOpen
      (m := 0) isOpen_Ioi (by decide)).continuousOn
  have hRow (x y : ℝ) (hx : x∈Ioc b T) (hy : y∈Ioo (-ε) 0) :
      N (x,y) ≤ ENNReal.ofReal (-y)*(∫⁻ z in Ioc (x+y) x,g z) := by
    have hxy : 0<x+y := by linarith [hx.1,hy.1]
    have hxx : x+y≤x := by linarith [hy.2]
    have hB := Bridges.taylorRemainderIntervalNorm F hF (x+y) x hxy hxx
    rw [show x+y-x=y by ring,show x-(x+y)= -y by ring] at hB
    dsimp only [N]
    apply (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hB (Real.exp_nonneg _))).trans
    rw [show Real.exp (-r*x)*(-y*(∫ z in (x+y)..x,|deriv (deriv F) z|)) =
      -y*(Real.exp (-r*x)*(∫ z in (x+y)..x,|deriv (deriv F) z|)) by ring,
      ENNReal.ofReal_mul (neg_nonneg.mpr hy.2.le),intervalIntegral.integral_of_le hxx,
      ← integral_const_mul]
    have hI : IntegrableOn (fun z=>Real.exp (-r*x)*|deriv (deriv F) z|) (Ioc (x+y) x) := by
      apply IntegrableOn.mono_set _ Ioc_subset_Icc_self
      exact (continuousOn_const.mul
        ((hFt.mono fun z hz=>hxy.trans_le hz.1).abs)).integrableOn_Icc
    rw [ofReal_integral_eq_lintegral_ofReal hI (.of_forall fun _=>by positivity)]
    refine mul_le_mul_right ?_ (ENNReal.ofReal (-y))
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with z hz
    change ENNReal.ofReal (Real.exp (-r*x)*|deriv (deriv F) z|)≤_
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hz.2 (neg_nonpos.mpr hr))) (abs_nonneg _)
  change (∫⁻ x,(∫⁻ y,N (x,y) ∂ρ) ∂μ)≤_
  rw [lintegral_lintegral_swap (μ := μ) (ν := ρ) (f := fun x y=>N (x,y)) hN.aemeasurable]
  refine (lintegral_mono_ae (g := fun y => ENNReal.ofReal (y^2)*(∫⁻ z in Ioc (b-ε) T,g z)) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := ν)] with y hy
    have hy' : 0≤ -y := neg_nonneg.mpr hy.2.le
    calc
      _ ≤ ∫⁻ x,ENNReal.ofReal (-y)*(∫⁻ z in Ioc (x+y) x,g z) ∂μ :=
        lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))).mono
          fun x hx=>hRow x y hx hy)
      _ = ENNReal.ofReal (-y)*(∫⁻ x in Ioc b T,∫⁻ z in Ioc (x-(-y)) x,g z) := by
        have hM : Measurable (fun x=>∫⁻ z in Ioc (x+y) x,g z) := by
          let G := {p : ℝ × ℝ | p.1+y<p.2 ∧ p.2≤p.1}.indicator (fun p=>g p.2)
          have hGm : Measurable G := (hG.comp measurable_snd).indicator
            ((measurableSet_lt (measurable_fst.add_const y) measurable_snd).inter
              (measurableSet_le measurable_snd measurable_fst))
          have hE (x : ℝ) : (∫⁻ z,G (x,z)) = ∫⁻ z in Ioc (x+y) x,g z := by
            change (∫⁻ z,(Ioc (x+y) x).indicator g z)=_
            rw [lintegral_indicator measurableSet_Ioc]
          simp_rw [← hE]
          exact hGm.lintegral_prod_right'
        rw [lintegral_const_mul _ hM]
        simp_rw [sub_neg_eq_add]
        rfl
      _ ≤ ENNReal.ofReal (-y)*(ENNReal.ofReal (-y)*(∫⁻ z in Ioc (b-(-y)) T,g z)) :=
        mul_le_mul_right (Bridges.slidingWindowLIntegralBound g hG b T (-y) hy') _
      _ ≤ ENNReal.ofReal (y^2)*(∫⁻ z in Ioc (b-ε) T,g z) := by
        rw [← mul_assoc,← ENNReal.ofReal_mul hy',show (-y)*(-y)=y^2 by ring]
        exact mul_le_mul_right (lintegral_mono_set (Ioc_subset_Ioc_left (by linarith [hy.1]))) _
  · exact lintegral_mul_const _ (show Measurable (fun y : ℝ => ENNReal.ofReal (y^2)) from (measurable_id.pow_const 2).ennreal_ofReal)
