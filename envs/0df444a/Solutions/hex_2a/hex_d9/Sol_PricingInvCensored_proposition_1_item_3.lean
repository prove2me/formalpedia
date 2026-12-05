-- Prove2me | solution 1 for PricingInvCensored.proposition_1_item_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T23:37:34.356808+00:00
-- url     : https://prove2.me/submissions/60924939-1e76-4a76-a5d5-359754987f4a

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
    (hp : p ∈ Icc I.market.low I.market.high)
    (z : ℝ) (hz : I.market.cdf z = I.market.quantileLevel p) :
    PricingInvCensored.G I p = p * (∫ ε, min (I.market.demand p + ε) (I.market.demand p + z) ∂I.market.noise)
      - I.market.b * (∫ ε, max (ε - z) 0 ∂I.market.noise)
      - I.market.h * (∫ ε, max (z - ε) 0 ∂I.market.noise) := by
  have := hA.noise_prob
  set μ := I.market.noise with hμ
  set b := I.market.b
  set h := I.market.h
  set l := I.market.demand p
  have hb := hA.b_nonneg
  have hh := hA.h_pos
  have hp0 : 0 ≤ p := le_trans hA.low_nonneg hp.1
  have hbp : 0 ≤ b + p := by linarith
  -- the noise is integrable (compact support)
  have hε : Integrable (fun x : ℝ => x) μ := by
    obtain ⟨B, hB⟩ := hA.noise_compact
    refine Integrable.of_bound (C := B) measurable_id.aestronglyMeasurable ?_
    rw [ae_iff]
    simpa [not_le] using hB
  have hpp : ∀ c d : ℝ, Integrable (fun x : ℝ => max (c * x + d) 0) μ :=
    pos_part_integrable μ hε
  have i1 : ∀ w : ℝ, Integrable (fun x : ℝ => max (x - w) 0) μ := fun w => by
    simpa [sub_eq_add_neg] using hpp 1 (-w)
  have i2 : ∀ w : ℝ, Integrable (fun x : ℝ => max (w - x) 0) μ := fun w => by
    simpa [sub_eq_add_neg, add_comm] using hpp (-1) w
  -- cost of stocking λ + w
  let g : ℝ → ℝ := fun w => (b + p) * (∫ x, max (x - w) 0 ∂μ) + h * (∫ x, max (w - x) 0 ∂μ)
  have hQ : ∀ y, I.market.Q p y = p * l - g (y - l) := by
    intro y
    simp only [ChenChaoShiSALA.Regret.Market.Q, g]
    have e1 : (fun x : ℝ => max (l + x - y) 0) = fun x => max (x - (y - l)) 0 := by
      funext x; ring_nf
    have e2 : (fun x : ℝ => max (y - l - x) 0) = fun x => max ((y - l) - x) 0 := rfl
    rw [e1]
    ring
  -- indicator of {ε ≤ z}
  let ind : ℝ → ℝ := (Iic z).indicator (fun _ => (1 : ℝ))
  have hind : Integrable ind μ := (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have hint_ind : ∫ x, ind x ∂μ = I.market.cdf z := by
    simp only [ind]
    rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have hsum : (b + p + h) * I.market.cdf z = b + p := by
    have hne : b + p + h ≠ 0 := by positivity
    rw [hz]
    show (b + p + h) * ((b + p) / (b + p + h)) = b + p
    field_simp
  -- newsvendor optimality of z
  have key : ∀ w, g z ≤ g w := by
    intro w
    have pt : ∀ x : ℝ, (b + p) * max (x - z) 0 + h * max (z - x) 0
        + (w - z) * ((b + p + h) * ind x - (b + p))
        ≤ (b + p) * max (x - w) 0 + h * max (w - x) 0 := by
      intro x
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
    have a12 : Integrable (fun x : ℝ => (b + p) * max (x - z) 0 + h * max (z - x) 0) μ :=
      a1.add a2
    have a3 : Integrable (fun x : ℝ => (b + p + h) * ind x) μ := hind.const_mul _
    have a4 : Integrable (fun x : ℝ => (b + p + h) * ind x - (b + p)) μ :=
      a3.sub (integrable_const _)
    have a5 : Integrable (fun x : ℝ => (w - z) * ((b + p + h) * ind x - (b + p))) μ :=
      a4.const_mul _
    have c1 : Integrable (fun x : ℝ => (b + p) * max (x - w) 0) μ := (i1 w).const_mul _
    have c2 : Integrable (fun x : ℝ => h * max (w - x) 0) μ := (i2 w).const_mul _
    have hm := integral_mono (a12.add a5) (c1.add c2) pt
    simp only [Pi.add_apply] at hm
    rw [integral_add a12 a5, integral_add a1 a2, integral_add c1 c2] at hm
    simp only [integral_const_mul] at hm
    rw [integral_sub a3 (integrable_const _), integral_const_mul, hint_ind, hsum] at hm
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero,
      add_zero] at hm
    simpa [g] using hm
  -- G is attained at λ + z
  have hG : PricingInvCensored.G I p = I.market.Q p (l + z) := by
    unfold PricingInvCensored.G
    apply le_antisymm
    · refine ciSup_le fun y => ?_
      rw [hQ y, hQ (l + z)]; simp only [add_sub_cancel_left]; linarith [key (y - l)]
    · exact le_ciSup (f := fun y => I.market.Q p y)
        ⟨I.market.Q p (l + z), by
          rintro _ ⟨y, rfl⟩; dsimp only; rw [hQ y, hQ (l + z)]; simp only [add_sub_cancel_left]
          linarith [key (y - l)]⟩ (l + z)
  rw [hG, hQ]
  simp only [add_sub_cancel_left, g]
  have hmin : (fun x : ℝ => min (l + x) (l + z)) = fun x => l + x - max (x - z) 0 := by
    funext x
    rcases le_total x z with hx | hx
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have hl : Integrable (fun x : ℝ => l + x) μ := (integrable_const l).add hε
  rw [hmin, integral_sub hl (i1 z),
    integral_add (integrable_const l) hε, hA.noise_mean]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring
