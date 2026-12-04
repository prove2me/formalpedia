-- Prove2me | solution 1 for commonClockRangeEstimatorYieldsDeterministicProportionalityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:54:34.525462+00:00
-- url     : https://prove2.me/submissions/cd638274-f7e0-4e7c-836d-740084d6374b

import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
set_option autoImplicit false

private theorem clockCanIncreaseIffSupportAbove
    (f : StieltjesFunction NNReal) (t : NNReal) :
    (∃ u : NNReal, f t < f u) ↔ ∃ u : NNReal, t < u ∧ u ∈ f.measure.support := by
  constructor
  · rintro ⟨u,hu⟩
    have hP : 0 < f.measure (Ioc t u) := by
      rw [f.measure_Ioc,ENNReal.ofReal_pos]
      exact sub_pos.mpr hu
    by_contra! hn
    have hs : Ioc t u ⊆ f.measure.supportᶜ := fun _ hx => hn _ hx.1
    have he := measure_mono (μ := f.measure) hs
    rw [Measure.measure_compl_support] at he
    exact (not_le_of_gt hP) he
  · rintro ⟨u,htu,hu⟩
    have hu1 : u < u+1 := lt_add_of_pos_right _ zero_lt_one
    have hP := (Measure.mem_support_iff_forall u).mp hu (Ioc t (u+1)) (Ioc_mem_nhds htu hu1)
    rw [f.measure_Ioc,ENNReal.ofReal_pos] at hP
    exact ⟨u+1,sub_pos.mp hP⟩

private theorem continuousClockScaleExtendsAcrossTerminalPlateauV1
    (f g : StieltjesFunction NNReal)
    (hf : Continuous f) (hg : Continuous g) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hSupp : f.measure.support = g.measure.support)
    (c : ℝ) (hc : 0 < c)
    (hEq : ∀ t : NNReal, (∃ u : NNReal, f t < f u) → g t = c * f t) :
    ∀ t : NNReal, g t = c * f t := by
  have hm (t : NNReal) : (∃ u : NNReal, f t < f u) ↔ ∃ u : NNReal, g t < g u := by
    rw [clockCanIncreaseIffSupportAbove,clockCanIncreaseIffSupportAbove,hSupp]
  have hF (t : NNReal) : 0 ≤ f t := hf0 ▸ f.mono (show (0:NNReal) ≤ t from bot_le)
  have hG (t : NNReal) : 0 ≤ g t := hg0 ▸ g.mono (show (0:NNReal) ≤ t from bot_le)
  intro t
  apply le_antisymm
  · by_contra! h
    obtain ⟨y,hy,hy'⟩ := exists_between h
    obtain ⟨r,hr,hry⟩ := (intermediate_value_Icc (show (0:NNReal) ≤ t from bot_le)
      hg.continuousOn) ⟨by rw [hg0]; exact (mul_nonneg hc.le (hF t)).trans hy.le,hy'.le⟩
    have he : g r = c * f r := hEq r ((hm r).mpr ⟨t,hry ▸ hy'⟩)
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (f.mono hr.2) hc.le)) (he ▸ hry.symm ▸ hy)
  · by_contra! h
    have hdiv : g t / c < f t := (div_lt_iff₀ hc).mpr (by simpa [mul_comm c] using h)
    obtain ⟨y,hy,hy'⟩ := exists_between hdiv
    obtain ⟨r,hr,hry⟩ := (intermediate_value_Icc (show (0:NNReal) ≤ t from bot_le)
      hf.continuousOn) ⟨by rw [hf0]; exact (div_nonneg (hG t) hc.le).trans hy.le,hy'.le⟩
    have he := hEq r ⟨t,hry ▸ hy'⟩
    have hgt : g t < c*y := by simpa [mul_comm c] using (div_lt_iff₀ hc).mp hy
    exact (not_lt_of_ge (g.mono hr.2)) (by rwa [← hry,← he] at hgt)

private theorem commonApproximantsDetermineDeterministicClockScaleV1
    {A : Type} (C : ℕ → A → ℝ) (a b : ℕ → ℝ)
    (ha : ∀ n, a n ≠ 0) (hb : ∀ n, b n ≠ 0)
    (L M : A → ℝ)
    (hL : ∀ x, Tendsto (fun n => C n x / a n) atTop (𝓝 (L x)))
    (hM : ∀ x, Tendsto (fun n => C n x / b n) atTop (𝓝 (M x)))
    (x₀ : A) (hxL : 0 < L x₀) (hxM : 0 < M x₀) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => a n / b n) atTop (𝓝 c) ∧
      ∀ x, M x = c * L x := by
  let c := M x₀ / L x₀
  have hc : 0 < c := div_pos hxM hxL
  have ht : Tendsto (fun n => a n / b n) atTop (𝓝 c) := by
    have hm := (hM x₀).div (hL x₀) hxL.ne'
    have hev : ∀ᶠ n in atTop, C n x₀ ≠ 0 := by
      filter_upwards [(hL x₀).eventually_ne hxL.ne'] with n hn hz
      exact hn (by rw [hz,zero_div])
    apply hm.congr'
    filter_upwards [hev] with n hn
    change (C n x₀ / b n) / (C n x₀ / a n) = a n / b n
    field_simp [ha n,hb n,hn]
  refine ⟨c,hc,ht,?_⟩
  intro x
  apply tendsto_nhds_unique (hM x)
  apply (ht.mul (hL x)).congr'
  filter_upwards [] with n
  field_simp [ha n,hb n]

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f g : Ω → StieltjesFunction NNReal)
    (E : ℕ → Ω → NNReal → ℝ) (a b : ℕ → ℝ) (ha : ∀ n, a n ≠ 0) (hb : ∀ n, b n ≠ 0)
    (hGood : ∀ᵐ w ∂P, Continuous (f w) ∧ Continuous (g w) ∧
      f w 0 = 0 ∧ g w 0 = 0 ∧ (f w).measure.support = (g w).measure.support ∧
      (∀ t : NNReal, 0 < t → 0 < f w t ∧ 0 < g w t) ∧
      ∀ t : NNReal, (∃ u, f w t < f w u) →
        Tendsto (fun n => E n w t/a n) atTop (𝓝 (f w t)) ∧
        Tendsto (fun n => E n w t/b n) atTop (𝓝 (g w t))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ w ∂P, ∀ t, g w t = c * f w t := by
  let S : Set Ω := {w | Continuous (f w) ∧ Continuous (g w) ∧
      f w 0 = 0 ∧ g w 0 = 0 ∧ (f w).measure.support = (g w).measure.support ∧
      (∀ t : NNReal, 0 < t → 0 < f w t ∧ 0 < g w t) ∧
      ∀ t : NNReal, (∃ u, f w t < f w u) →
        Tendsto (fun n => E n w t/a n) atTop (𝓝 (f w t)) ∧
        Tendsto (fun n => E n w t/b n) atTop (𝓝 (g w t))}
  have hS : ∀ᵐ w ∂P, w ∈ S := hGood
  let A := {z : S × NNReal // ∃ u, f z.1 z.2 < f z.1 u}
  let L (x : A) := f x.val.1 x.val.2
  let M (x : A) := g x.val.1 x.val.2
  let Y (n : ℕ) (x : A) := E n x.val.1 x.val.2
  have hL (x : A) : Tendsto (fun n => Y n x/a n) atTop (𝓝 (L x)) :=
    (x.val.1.property.2.2.2.2.2.2 x.val.2 x.property).1
  have hM (x : A) : Tendsto (fun n => Y n x/b n) atTop (𝓝 (M x)) :=
    (x.val.1.property.2.2.2.2.2.2 x.val.2 x.property).2
  obtain ⟨w,hw⟩ := hS.exists
  have hf : 0 < f w 1 := (hw.2.2.2.2.2.1 1 zero_lt_one).1
  obtain ⟨t,ht,he⟩ := (intermediate_value_Icc (show (0:NNReal) ≤ 1 from bot_le)
    hw.1.continuousOn) (show f w 1/2 ∈ Icc (f w 0) (f w 1) from by
      rw [hw.2.2.1]; exact ⟨by positivity,by linarith⟩)
  have hft : 0 < f w t := by rw [he]; positivity
  have htp : 0 < t := by
    by_contra! ht0
    have hz : t = 0 := le_antisymm ht0 bot_le
    rw [hz,hw.2.2.1] at hft
    exact (lt_irrefl _ hft)
  let x₀ : A := ⟨(⟨w,hw⟩,t),1,by change f w t < f w 1; rw [he]; linarith⟩
  have hgt : 0 < g w t := (hw.2.2.2.2.2.1 t htp).2
  obtain ⟨c,hc,_,hE⟩ := commonApproximantsDetermineDeterministicClockScaleV1 Y a b ha hb L M
    hL hM x₀ hft hgt
  refine ⟨c,hc,?_⟩
  filter_upwards [hS] with w hw
  apply continuousClockScaleExtendsAcrossTerminalPlateauV1 (f w) (g w) hw.1 hw.2.1
    hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 c hc
  intro t ht
  exact hE ⟨(⟨w,hw⟩,t),ht⟩
