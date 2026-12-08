-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.finite_activity_liquidation_hjb
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T13:51:01.727918+00:00
-- url     : https://prove2.me/submissions/14241226-67b5-45f3-9176-d07e8eab035f

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q S K : ℝ) (hq : 0 < q) (hK : 0 < K) (hK1 : K ≤ 1)
    (hσ : X.σ = 0)
    (hI0 : IntegrableOn (fun y : ℝ => y) (Iio (0 : ℝ)) X.ν)
    (hth : X.drift < K * (∫ y in Iio (0 : ℝ), -y ∂X.ν) + S*q)
    (x : ℝ) (hx : 0 < x) :
    let v := fun z : ℝ => S+K*z+(1-K)*max z 0
    deriv v x = 1 ∧ X.GeneratorIntegrable v x ∧ X.generator v x ≤ q*v x := by
  let v := fun z : ℝ => S+K*z+(1-K)*max z 0
  change deriv v x = 1 ∧ X.GeneratorIntegrable v x ∧ X.generator v x ≤ q*v x
  have hv (z : ℝ) (hz : 0 ≤ z) : v z = S+z := by dsimp [v]; rw [max_eq_left hz]; ring
  have hvd : HasDerivAt v 1 x := by
    refine ((hasDerivAt_id x).const_add S).congr_of_eventuallyEq ?_
    exact (eventually_gt_nhds hx).mono (fun z hz => hv z hz.le)
  let μ := X.ν.restrict (Iio (0 : ℝ))
  have hI : IntegrableOn (fun y : ℝ => |y|) (Iio (0 : ℝ)) X.ν := hI0.abs
  let a (y : ℝ) := v (x+y)-v x
  let b := (Ioo (-1 : ℝ) 1).indicator (fun y : ℝ => y)
  have he : ∀ᵐ y ∂μ, y ∈ Iio (0 : ℝ) := ae_restrict_mem measurableSet_Iio
  have haB (y : ℝ) (hy : y < 0) : y ≤ a y ∧ a y ≤ K*y := by
    rw [show a y = v (x+y)-(S+x) from by dsimp [a]; rw [hv x hx.le]]
    by_cases h : 0 ≤ x+y
    · rw [hv _ h]
      have h' := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hK1) hy.le
      constructor <;> linarith
    · dsimp [v]
      rw [max_eq_right (not_le.mp h).le]
      have h' := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hK1) (not_le.mp h).le
      have h'' := mul_nonneg (sub_nonneg.mpr hK1) hx.le
      constructor <;> nlinarith
  have hvC : Continuous v := by
    unfold v
    fun_prop
  have ha : Integrable a μ := by
    apply hI.mono'
      ((hvC.measurable.comp (measurable_const.add measurable_id)).sub measurable_const).aestronglyMeasurable
    filter_upwards [he] with y hy
    have H := haB y (mem_Iio.mp hy)
    change ‖a y‖ ≤ |y|
    rw [Real.norm_eq_abs,abs_of_nonpos (H.2.trans (mul_nonpos_of_nonneg_of_nonpos hK.le hy.le)),
      abs_of_nonpos hy.le]
    linarith [H.1]
  have hb : Integrable b μ := by
    refine hI.mono' (measurable_id.indicator measurableSet_Ioo).aestronglyMeasurable ?_
    exact ae_of_all _ (fun y => by
      by_cases hy : y ∈ Ioo (-1 : ℝ) 1
      · simp [b,indicator_of_mem hy,Real.norm_eq_abs]
      · simp [b,indicator_of_notMem hy])
  have hKern : SpectrallyNegativeLevy.generatorIntegrand v x = fun y => a y - b y := by
    funext y
    unfold SpectrallyNegativeLevy.generatorIntegrand
    rw [hvd.deriv]
    by_cases hy : y ∈ Ioo (-1 : ℝ) 1
    · simp [a,b,indicator_of_mem hy]
    · simp [a,b,indicator_of_notMem hy]
  have hbEq : (∫ y, b y ∂μ) = ∫ y in Ioo (-1 : ℝ) 0, y ∂X.ν := by
    rw [show b = (Ioo (-1 : ℝ) 1).indicator (fun y : ℝ => y) from rfl, integral_indicator measurableSet_Ioo]
    change (∫ y, y ∂((X.ν.restrict (Iio (0 : ℝ))).restrict (Ioo (-1 : ℝ) 1))) = _
    rw [Measure.restrict_restrict measurableSet_Ioo]
    congr 2
    ext y
    simp only [mem_inter_iff, mem_Ioo, mem_Iio]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans zero_lt_one⟩,h.2⟩⟩
  have haI : (∫ y, a y ∂μ) ≤ -(K * (∫ y in Iio (0 : ℝ), -y ∂X.ν)) := by
    rw [integral_neg, mul_neg,neg_neg,← integral_const_mul]
    refine integral_mono_ae ha (hI0.const_mul K) ?_
    filter_upwards [he] with y hy using (haB y (mem_Iio.mp hy)).2
  refine ⟨hvd.deriv, ?_, ?_⟩
  · unfold SpectrallyNegativeLevy.GeneratorIntegrable
    rw [hKern]
    exact ha.sub hb
  · unfold SpectrallyNegativeLevy.generator
    rw [hσ,hvd.deriv,hKern,integral_sub ha hb,hbEq,hv x hx.le]
    unfold SpectrallyNegativeLevy.drift at hth
    nlinarith
