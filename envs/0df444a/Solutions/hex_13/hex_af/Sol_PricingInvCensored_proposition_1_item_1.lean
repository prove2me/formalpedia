-- Prove2me | solution 1 for PricingInvCensored.proposition_1_item_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T00:03:32.922917+00:00
-- url     : https://prove2.me/submissions/779fa7cf-3683-43ea-b992-35ea76f6d1c0

import Mathlib
import Definitions.hex_a4.hex_0b.Def_PricingInvCensored_Model

open MeasureTheory Set Filter Topology

namespace PricingInvCensored

lemma pos_part_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hε : Integrable (fun x : ℝ => x) μ) (c d : ℝ) :
    Integrable (fun x : ℝ => max (c * x + d) 0) μ := by
  have h1 : Integrable (fun x : ℝ => c * x + d) μ := (hε.const_mul c).add (integrable_const d)
  exact h1.sup (integrable_const 0)

/-- A function squeezed between `D z` and `D w` on slopes has derivative `D z` when `D` is
continuous at `z`. -/
lemma hasDerivAt_of_slope_bounds (g D : ℝ → ℝ) (z : ℝ) (hD : ContinuousAt D z)
    (hsub : ∀ a c : ℝ, (c - a) * D a ≤ g c - g a) : HasDerivAt g (D z) z := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hlo : Tendsto (fun w => min (D z) (D w)) (𝓝[≠] z) (𝓝 (D z)) := by
    have : Tendsto (fun w => min (D z) (D w)) (𝓝 z) (𝓝 (min (D z) (D z))) :=
      tendsto_const_nhds.min hD
    rw [min_self] at this; exact this.mono_left nhdsWithin_le_nhds
  have hhi : Tendsto (fun w => max (D z) (D w)) (𝓝[≠] z) (𝓝 (D z)) := by
    have : Tendsto (fun w => max (D z) (D w)) (𝓝 z) (𝓝 (max (D z) (D z))) :=
      tendsto_const_nhds.max hD
    rw [max_self] at this; exact this.mono_left nhdsWithin_le_nhds
  have hb : ∀ w, w ≠ z → min (D z) (D w) ≤ slope g z w ∧ slope g z w ≤ max (D z) (D w) := by
    intro w hw
    rw [slope_def_field]
    have h1 := hsub z w
    have h2 := hsub w z
    rcases lt_or_gt_of_ne hw with hlt | hgt
    · have hn : w - z < 0 := by linarith
      constructor
      · refine le_trans (min_le_right _ _) ?_
        rw [le_div_iff_of_neg hn]; linarith
      · refine le_trans ?_ (le_max_left _ _)
        rw [div_le_iff_of_neg hn]; linarith
    · have hn : 0 < w - z := by linarith
      constructor
      · refine le_trans (min_le_left _ _) ?_
        rw [le_div_iff₀ hn]; linarith
      · refine le_trans ?_ (le_max_right _ _)
        rw [div_le_iff₀ hn]; linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with w hw using (hb w hw).1
  · filter_upwards [self_mem_nhdsWithin] with w hw using (hb w hw).2

end PricingInvCensored

open PricingInvCensored in
theorem solution (I : PricingInvCensored.Instance) (pStar yStar : ℝ)
    (hA : PricingInvCensored.Assumption1 I pStar yStar) (p : ℝ)
    (hp : p ∈ Icc I.market.low I.market.high) :
    ConcaveOn ℝ univ (I.market.Q p) ∧
      (∀ y : ℝ, HasDerivAt (I.market.Q p)
        (I.market.b + p - (I.market.b + p + I.market.h) * I.market.cdf (y - I.market.demand p))
        y) ∧
      Continuous (fun y : ℝ =>
        I.market.b + p - (I.market.b + p + I.market.h) * I.market.cdf (y - I.market.demand p)) ∧
      (∀ y : ℝ, ContinuousAt I.f (y - I.market.demand p) →
        HasDerivAt (fun y' : ℝ =>
            I.market.b + p - (I.market.b + p + I.market.h) * I.market.cdf (y' - I.market.demand p))
          (-(I.market.b + p + I.market.h) * I.f (y - I.market.demand p)) y) ∧
      (∀ y : ℝ, -(I.market.b + p + I.market.h) * I.f (y - I.market.demand p) ≤ 0) := by
  have := hA.noise_prob
  set μ := I.market.noise with hμ
  set b := I.market.b
  set h := I.market.h
  set l := I.market.demand p
  set f := I.f
  set F := I.market.cdf with hF
  have hb := hA.b_nonneg
  have hh := hA.h_pos
  have hp0 : 0 ≤ p := le_trans hA.low_nonneg hp.1
  have hbp : 0 ≤ b + p := by linarith
  have hbph : 0 < b + p + h := by linarith
  have hfm : Measurable f := hA.f_measurable
  have hf0 : ∀ x, 0 ≤ f x := hA.f_nonneg
  have hμd : μ = volume.withDensity (fun x => ENNReal.ofReal (f x)) := hA.noise_density
  have hμapp : ∀ s, MeasurableSet s → μ s = ∫⁻ x in s, ENNReal.ofReal (f x) := fun s hs => by
    rw [hμd, withDensity_apply _ hs]
  have hfint : Integrable f := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf0)]
    have := hμapp univ MeasurableSet.univ
    rw [Measure.restrict_univ] at this
    rw [← this]; exact measure_lt_top _ _
  have hFint : ∀ x, F x = ∫ t in Iic x, f t := fun x => by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0)
      hfm.aestronglyMeasurable, ← hμapp _ measurableSet_Iic]
    rfl
  have hFeq : F = fun x => (∫ t in Iic 0, f t) + ∫ t in (0:ℝ)..x, f t := by
    funext x
    rw [hFint x, ← intervalIntegral.integral_Iic_sub_Iic hfint.integrableOn hfint.integrableOn]
    ring
  have hFcont : Continuous F := by
    rw [hFeq]
    exact continuous_const.add
      (intervalIntegral.continuous_primitive (fun _ _ => hfint.intervalIntegrable) 0)
  have hFmono : Monotone F := fun x y hxy =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iic_subset_Iic.mpr hxy))
  obtain ⟨B, hB⟩ := hA.noise_compact
  have hε : Integrable (fun x : ℝ => x) μ := by
    refine Integrable.of_bound (C := B) measurable_id.aestronglyMeasurable ?_
    rw [ae_iff]
    simpa [not_le] using hB
  have hpp : ∀ c d : ℝ, Integrable (fun x : ℝ => max (c * x + d) 0) μ :=
    pos_part_integrable μ hε
  have i1 : ∀ w : ℝ, Integrable (fun x : ℝ => max (x - w) 0) μ := fun w => by
    simpa [sub_eq_add_neg] using hpp 1 (-w)
  have i2 : ∀ w : ℝ, Integrable (fun x : ℝ => max (w - x) 0) μ := fun w => by
    simpa [sub_eq_add_neg, add_comm] using hpp (-1) w
  let g : ℝ → ℝ := fun w => (b + p) * (∫ x, max (x - w) 0 ∂μ) + h * (∫ x, max (w - x) 0 ∂μ)
  let D : ℝ → ℝ := fun w => (b + p + h) * F w - (b + p)
  have hQ : ∀ y, I.market.Q p y = p * l - g (y - l) := by
    intro y
    simp only [ChenChaoShiSALA.Regret.Market.Q, g]
    have e1 : (fun x : ℝ => max (l + x - y) 0) = fun x => max (x - (y - l)) 0 := by
      funext x; ring_nf
    rw [e1]
    ring
  -- subgradient inequality for g
  have hsub : ∀ z w : ℝ, (w - z) * D z ≤ g w - g z := by
    intro z w
    let ind : ℝ → ℝ := (Iic z).indicator (fun _ => (1 : ℝ))
    have hind : Integrable ind μ := (integrable_const (1 : ℝ)).indicator measurableSet_Iic
    have hint_ind : ∫ x, ind x ∂μ = F z := by
      simp only [ind]
      rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]
      rfl
    let L : ℝ → ℝ := fun x => (b + p) * max (x - z) 0 + h * max (z - x) 0
        + (w - z) * ((b + p + h) * ind x - (b + p))
    let R : ℝ → ℝ := fun x => (b + p) * max (x - w) 0 + h * max (w - x) 0
    have pt : ∀ x : ℝ, L x ≤ R x := by
      intro x
      simp only [L, R]
      by_cases hx : x ≤ z
      · have : ind x = 1 := by simp [ind, hx]
        rw [this, max_eq_left (by linarith : (0:ℝ) ≤ z - x),
          max_eq_right (by linarith : x - z ≤ 0)]
        have h1 : w - x ≤ max (w - x) 0 := le_max_left _ _
        have h2 : 0 ≤ max (x - w) 0 := le_max_right _ _
        nlinarith [mul_le_mul_of_nonneg_left h1 hh.le, mul_nonneg hbp h2]
      · push Not at hx
        have : ind x = 0 := by simp [ind, not_le.mpr hx]
        rw [this, max_eq_right (by linarith : z - x ≤ 0),
          max_eq_left (by linarith : (0:ℝ) ≤ x - z)]
        have h1 : x - w ≤ max (x - w) 0 := le_max_left _ _
        have h2 : 0 ≤ max (w - x) 0 := le_max_right _ _
        nlinarith [mul_le_mul_of_nonneg_left h1 hbp, mul_nonneg hh.le h2]
    have a1 : Integrable (fun x : ℝ => (b + p) * max (x - z) 0) μ := (i1 z).const_mul _
    have a2 : Integrable (fun x : ℝ => h * max (z - x) 0) μ := (i2 z).const_mul _
    have a3 : Integrable (fun x : ℝ => (b + p + h) * ind x) μ := hind.const_mul _
    have a4 : Integrable (fun x : ℝ => (b + p + h) * ind x - (b + p)) μ :=
      a3.sub (integrable_const _)
    have a5 : Integrable (fun x : ℝ => (w - z) * ((b + p + h) * ind x - (b + p))) μ :=
      a4.const_mul _
    have c1 : Integrable (fun x : ℝ => (b + p) * max (x - w) 0) μ := (i1 w).const_mul _
    have c2 : Integrable (fun x : ℝ => h * max (w - x) 0) μ := (i2 w).const_mul _
    have hL : ∫ x, L x ∂μ = g z + (w - z) * D z := by
      simp only [L]
      have e1 := integral_add (a1.add a2) a5
      have e2 := integral_add a1 a2
      simp only [Pi.add_apply] at e1 e2
      rw [e1, e2]
      simp only [integral_const_mul]
      rw [integral_sub a3 (integrable_const _), integral_const_mul, hint_ind]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, g, D]
    have hR : ∫ x, R x ∂μ = g w := by
      simp only [R]
      rw [integral_add c1 c2]
      simp only [integral_const_mul, g]
    have hLi : Integrable L μ := (a1.add a2).add a5
    have hRi : Integrable R μ := c1.add c2
    have := integral_mono hLi hRi pt
    rw [hL, hR] at this
    linarith
  have hDcont : Continuous D := continuous_const.mul hFcont |>.sub continuous_const
  have hgd : ∀ z, HasDerivAt g (D z) z := fun z =>
    hasDerivAt_of_slope_bounds g D z hDcont.continuousAt hsub
  have hQfun : I.market.Q p = fun y => p * l - g (y - l) := funext hQ
  have hQd : ∀ y : ℝ, HasDerivAt (I.market.Q p) (b + p - (b + p + h) * F (y - l)) y := by
    intro y
    rw [hQfun]
    have := ((hgd (y - l)).comp_sub_const y l).const_sub (p * l)
    exact this.congr_deriv (by simp only [D]; ring)
  have hFcd : ∀ u, ContinuousAt f u → HasDerivAt F (f u) u := by
    intro u hu
    rw [hFeq]
    exact (intervalIntegral.integral_hasDerivAt_right hfint.intervalIntegrable
      hfm.stronglyMeasurable.stronglyMeasurableAtFilter hu).const_add _
  refine ⟨?_, hQd, ?_, ?_, ?_⟩
  · refine Antitone.concaveOn_univ_of_deriv (fun y => (hQd y).differentiableAt) ?_
    intro y y' hyy
    rw [(hQd y).deriv, (hQd y').deriv]
    have := hFmono (by linarith : y - l ≤ y' - l)
    nlinarith
  · exact continuous_const.sub (continuous_const.mul (hFcont.comp (continuous_id.sub continuous_const)))
  · intro y hy
    have := (((hFcd _ hy).comp_sub_const y l).const_mul (b + p + h)).const_sub (b + p)
    exact this.congr_deriv (by ring)
  · intro y
    have := hf0 (y - l)
    nlinarith
