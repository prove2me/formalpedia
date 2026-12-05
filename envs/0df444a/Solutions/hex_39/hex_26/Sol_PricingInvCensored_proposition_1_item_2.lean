-- Prove2me | solution 1 for PricingInvCensored.proposition_1_item_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T00:00:11.52841+00:00
-- url     : https://prove2.me/submissions/1de1e5f3-21e3-466d-ba66-25d9b472f8b5

import Mathlib
import Definitions.hex_a4.hex_0b.Def_PricingInvCensored_Model

open MeasureTheory Set

namespace PricingInvCensored

lemma pos_part_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hε : Integrable (fun x : ℝ => x) μ) (c d : ℝ) :
    Integrable (fun x : ℝ => max (c * x + d) 0) μ := by
  have h1 : Integrable (fun x : ℝ => c * x + d) μ := (hε.const_mul c).add (integrable_const d)
  exact h1.sup (integrable_const 0)

end PricingInvCensored

open PricingInvCensored in
theorem solution (I : PricingInvCensored.Instance) (pStar yStar : ℝ)
    (hA : PricingInvCensored.Assumption1 I pStar yStar) (p : ℝ)
    (hp : p ∈ Icc I.market.low I.market.high) :
    ∃ z : ℝ, I.market.cdf z = (∫ t in Iic z, I.f t) ∧
      I.market.cdf z = I.market.quantileLevel p ∧
      (∀ z' : ℝ, I.market.cdf z' = I.market.quantileLevel p → z' = z) ∧
      (∀ y : ℝ, I.market.Q p y ≤ I.market.Q p (I.market.demand p + z)) ∧
      (∀ y : ℝ, (∀ y' : ℝ, I.market.Q p y' ≤ I.market.Q p y) →
        y = I.market.demand p + z) := by
  have := hA.noise_prob
  set μ := I.market.noise with hμ
  set b := I.market.b
  set h := I.market.h
  set l := I.market.demand p
  set f := I.f
  set F := I.market.cdf with hF
  set q := I.market.quantileLevel p with hq
  have hb := hA.b_nonneg
  have hh := hA.h_pos
  have hp0 : 0 ≤ p := le_trans hA.low_nonneg hp.1
  have hbp : 0 ≤ b + p := by linarith
  have hbph : 0 < b + p + h := by linarith
  have hfm : Measurable f := hA.f_measurable
  have hf0 : ∀ x, 0 ≤ f x := hA.f_nonneg
  have hμd : μ = volume.withDensity (fun x => ENNReal.ofReal (f x)) := hA.noise_density
  -- the cdf is the integral of the density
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
  -- continuity of the cdf
  have hFcont : Continuous F := by
    have e : F = fun x => (∫ t in Iic 0, f t) + ∫ t in (0:ℝ)..x, f t := by
      funext x
      rw [hFint x, ← intervalIntegral.integral_Iic_sub_Iic hfint.integrableOn hfint.integrableOn]
      ring
    rw [e]
    exact continuous_const.add
      (intervalIntegral.continuous_primitive (fun _ _ => hfint.intervalIntegrable) 0)
  -- monotonicity and the measure of a band
  have hFmono : Monotone F := fun x y hxy =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iic_subset_Iic.mpr hxy))
  have hIoc : ∀ a c, a ≤ c → μ (Ioc a c) = 0 → F a = F c := fun a c hac h0 => by
    have : μ (Iic c) = μ (Iic a) := by
      rw [← Iic_union_Ioc_eq_Iic hac, measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
        h0, add_zero]
    simp only [hF, ChenChaoShiSALA.Regret.Market.cdf]
    rw [← hμ, this]
  -- φ bounds
  have hq0 : 0 ≤ q := div_nonneg hbp hbph.le
  have hq1 : q ≤ 1 := (div_le_one hbph).mpr (by linarith)
  have hφmono : ∀ p₁ p₂, 0 ≤ I.market.b + p₁ → p₁ ≤ p₂ →
      I.market.quantileLevel p₁ ≤ I.market.quantileLevel p₂ := fun p₁ p₂ h1 h12 => by
    simp only [ChenChaoShiSALA.Regret.Market.quantileLevel]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hqlo : I.market.quantileLevel I.market.low ≤ q :=
    hφmono _ _ (by linarith [hA.low_nonneg]) hp.1
  have hqhi : q ≤ I.market.quantileLevel I.market.high := hφmono _ _ hbp hp.2
  -- uniqueness of the quantile
  have huniq : ∀ z₁ z₂, F z₁ = q → F z₂ = q → z₁ < z₂ → False := by
    intro z₁ z₂ h1 h2 h12
    have hband : ∀ u ∈ Ioo z₁ z₂, I.kappa ≤ f u := fun u hu => by
      have a1 := hFmono hu.1.le
      have a2 := hFmono hu.2.le
      exact (hA.band u (by linarith) (by linarith)).1
    have hpos : 0 < μ (Ioo z₁ z₂) := by
      rw [hμapp _ measurableSet_Ioo]
      calc (0 : ENNReal) < ENNReal.ofReal I.kappa * volume (Ioo z₁ z₂) := by
            rw [Real.volume_Ioo]
            exact ENNReal.mul_pos (by simpa using hA.kappa_pos) (by simpa using h12)
        _ = ∫⁻ _ in Ioo z₁ z₂, ENNReal.ofReal I.kappa := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in Ioo z₁ z₂, ENNReal.ofReal (f x) :=
            setLIntegral_mono (by fun_prop) fun x hx => ENNReal.ofReal_le_ofReal (hband x hx)
    have hzero : μ (Ioc z₁ z₂) = 0 := by
      have : μ (Iic z₂) = μ (Iic z₁) + μ (Ioc z₁ z₂) := by
        rw [← measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
          Iic_union_Ioc_eq_Iic h12.le]
      have e : (μ (Iic z₂)).toReal = (μ (Iic z₁)).toReal := by
        change F z₂ = F z₁; rw [h1, h2]
      rw [ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at e
      rw [e] at this
      have hfin : μ (Iic z₁) ≠ ⊤ := measure_ne_top _ _
      exact (ENNReal.add_right_inj hfin).mp (this.symm.trans (add_zero _).symm)
    exact absurd (measure_mono_null Ioo_subset_Ioc_self hzero) hpos.ne'
  -- existence
  obtain ⟨B, hB⟩ := hA.noise_compact
  have hlow : F (-|B| - 1) = 0 := by
    have : μ (Iic (-|B| - 1)) = 0 := measure_mono_null (fun x hx => by
      simp only [mem_Iic] at hx; simp only [mem_ofPred_eq]
      rw [abs_of_neg (by linarith [abs_nonneg B])]; linarith [le_abs_self B]) hB
    simp only [hF, ChenChaoShiSALA.Regret.Market.cdf]; rw [← hμ, this]; rfl
  have hhigh : F (|B| + 1) = 1 := by
    have h0 : μ (Ioi (|B| + 1)) = 0 := measure_mono_null (fun x hx => by
      simp only [mem_Ioi] at hx; simp only [mem_ofPred_eq]
      rw [abs_of_pos (by linarith [abs_nonneg B])]; linarith [le_abs_self B]) hB
    have : μ (Iic (|B| + 1)) = 1 := by
      rw [← prob_compl_eq_zero_iff measurableSet_Iic, compl_Iic]; exact h0
    simp only [hF, ChenChaoShiSALA.Regret.Market.cdf]; rw [← hμ, this]; rfl
  obtain ⟨z, -, hz⟩ : q ∈ F '' Icc (-|B| - 1) (|B| + 1) :=
    intermediate_value_Icc (by linarith [abs_nonneg B]) hFcont.continuousOn
      ⟨by rw [hlow]; exact hq0, by rw [hhigh]; exact hq1⟩
  have hzuniq : ∀ z' : ℝ, F z' = q → z' = z := fun z' hz' => by
    rcases lt_trichotomy z' z with h | h | h
    · exact (huniq _ _ hz' hz h).elim
    · exact h
    · exact (huniq _ _ hz hz' h).elim
  -- newsvendor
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
  have hQ : ∀ y, I.market.Q p y = p * l - g (y - l) := by
    intro y
    simp only [ChenChaoShiSALA.Regret.Market.Q, g]
    have e1 : (fun x : ℝ => max (l + x - y) 0) = fun x => max (x - (y - l)) 0 := by
      funext x; ring_nf
    rw [e1]
    ring
  let ind : ℝ → ℝ := (Iic z).indicator (fun _ => (1 : ℝ))
  have hind : Integrable ind μ := (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have hint_ind : ∫ x, ind x ∂μ = F z := by
    simp only [ind]
    rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have hsum : (b + p + h) * F z = b + p := by
    rw [hz]
    show (b + p + h) * ((b + p) / (b + p + h)) = b + p
    field_simp
  -- g w - g z is the integral of a nonnegative gap, positive between z and w
  have key : ∀ w, g z ≤ g w ∧ (w ≠ z → g z < g w) := by
    intro w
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
    have ptlt : ∀ x ∈ Ioo (min w z) (max w z), L x < R x := by
      intro x hx
      simp only [L, R]
      by_cases hx' : x ≤ z
      · have : ind x = 1 := by simp [ind, hx']
        have hwx : w < x := by
          have := hx.1; rcases le_total w z with e | e
          · rwa [min_eq_left e] at this
          · rw [min_eq_right e] at this; linarith
        have hxz : x < z := by
          have := hx.2; rcases le_total w z with e | e
          · rwa [max_eq_right e] at this
          · rw [max_eq_left e] at this; linarith
        rw [this, max_eq_left (by linarith : (0:ℝ) ≤ z - x),
          max_eq_right (by linarith : x - z ≤ 0), max_eq_left (by linarith : (0:ℝ) ≤ x - w),
          max_eq_right (by linarith : w - x ≤ 0)]
        nlinarith
      · push Not at hx'
        have : ind x = 0 := by simp [ind, not_le.mpr hx']
        have hxw : x < w := by
          have := hx.2; rcases le_total w z with e | e
          · rw [max_eq_right e] at this; linarith
          · rwa [max_eq_left e] at this
        rw [this, max_eq_right (by linarith : z - x ≤ 0),
          max_eq_left (by linarith : (0:ℝ) ≤ x - z), max_eq_right (by linarith : x - w ≤ 0),
          max_eq_left (by linarith : (0:ℝ) ≤ w - x)]
        nlinarith
    have a1 : Integrable (fun x : ℝ => (b + p) * max (x - z) 0) μ := (i1 z).const_mul _
    have a2 : Integrable (fun x : ℝ => h * max (z - x) 0) μ := (i2 z).const_mul _
    have a3 : Integrable (fun x : ℝ => (b + p + h) * ind x) μ := hind.const_mul _
    have a4 : Integrable (fun x : ℝ => (b + p + h) * ind x - (b + p)) μ :=
      a3.sub (integrable_const _)
    have a5 : Integrable (fun x : ℝ => (w - z) * ((b + p + h) * ind x - (b + p))) μ :=
      a4.const_mul _
    have c1 : Integrable (fun x : ℝ => (b + p) * max (x - w) 0) μ := (i1 w).const_mul _
    have c2 : Integrable (fun x : ℝ => h * max (w - x) 0) μ := (i2 w).const_mul _
    have hLi : Integrable L μ := (a1.add a2).add a5
    have hRi : Integrable R μ := c1.add c2
    have hL : ∫ x, L x ∂μ = g z := by
      simp only [L]
      have e1 := integral_add (a1.add a2) a5
      have e2 := integral_add a1 a2
      simp only [Pi.add_apply] at e1 e2
      rw [e1, e2]
      simp only [integral_const_mul]
      rw [integral_sub a3 (integrable_const _), integral_const_mul, hint_ind, hsum]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero,
        add_zero, g]
    have hR : ∫ x, R x ∂μ = g w := by
      simp only [R]
      rw [integral_add c1 c2]
      simp only [integral_const_mul, g]
    refine ⟨hL ▸ hR ▸ integral_mono hLi hRi pt, fun hwz => ?_⟩
    rw [← hL, ← hR, ← sub_pos, ← integral_sub hRi hLi]
    rw [integral_pos_iff_support_of_nonneg (fun x => sub_nonneg.mpr (pt x)) (hRi.sub hLi)]
    refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo (min w z) (max w z)) fun x hx =>
      (sub_pos.mpr (ptlt x hx)).ne')
    rw [pos_iff_ne_zero]
    intro h0
    have hc : μ {max w z} = 0 := by
      rw [hμapp _ (measurableSet_singleton _)]
      exact setLIntegral_measure_zero _ _ (Real.volume_singleton)
    have hIoc0 : μ (Ioc (min w z) (max w z)) = 0 := by
      rw [← Ioo_union_right (min_le_max.lt_of_ne (by
        intro e; exact hwz (by
          rcases le_total w z with e' | e'
          · rw [min_eq_left e', max_eq_right e'] at e; exact e
          · rw [min_eq_right e', max_eq_left e'] at e; exact e.symm)))]
      exact measure_union_null h0 hc
    have hFF := hIoc _ _ min_le_max hIoc0
    apply hwz
    apply hzuniq
    rcases le_total w z with e | e
    · rw [min_eq_left e, max_eq_right e] at hFF; rw [hFF, hz]
    · rw [min_eq_right e, max_eq_left e] at hFF; rw [← hFF, hz]
  refine ⟨z, hFint z, hz, hzuniq, fun y => ?_, fun y hy => ?_⟩
  · rw [hQ y, hQ (l + z)]; simp only [add_sub_cancel_left]; linarith [(key (y - l)).1]
  · by_contra hne
    have h1 := hy (l + z)
    rw [hQ y, hQ (l + z)] at h1
    simp only [add_sub_cancel_left] at h1
    have := (key (y - l)).2 (fun e => hne (by rw [← e]; ring))
    linarith
