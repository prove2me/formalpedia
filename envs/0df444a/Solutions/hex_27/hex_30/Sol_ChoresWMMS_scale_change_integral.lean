-- Prove2me | solution 1 for ChoresWMMS.scale_change_integral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:02:43.169756+00:00
-- url     : https://prove2.me/submissions/a2fcdc2e-aed8-4055-8c3e-ad50a41c3d64

import Theorems.hex_62.hex_25.Thm_ChoresWMMS_upper_tail_integral

open Finset MeasureTheory Set ChoresWMMS

theorem solution {M : Type} [Fintype M] (p : M → ℝ) (Φ : ℝ → ℝ) (hΦm : Measurable Φ)
    (hΦ : ∀ t, 0 ≤ Φ t) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal
        ((∑ h, max (p h - a * Φ t) 0 - ∑ h, max (p h - b * Φ t) 0) / t) =
      ∫⁻ q in Ioc a b, ENNReal.ofReal (1 / q) *
        ∫⁻ t in Ioi 0, ENNReal.ofReal
          (q * Φ t * ((univ.filter (fun h => q * Φ t < p h)).card : ℝ) / t) := by
  set D : ℝ → ℝ := fun z => ((univ.filter (fun h => z < p h)).card : ℝ) with hD
  have hDanti : Antitone D := by
    intro x y hxy
    simp only [hD]
    exact_mod_cast Finset.card_le_card (by
      intro h hh; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢; linarith)
  have hDm : Measurable D := hDanti.measurable
  have hDnn : ∀ z, 0 ≤ D z := fun z => by simp only [hD]; positivity
  -- pointwise: LHS integrand as a lintegral over q
  have hpt : ∀ t, 0 < t →
      ENNReal.ofReal ((∑ h, max (p h - a * Φ t) 0 - ∑ h, max (p h - b * Φ t) 0) / t) =
        ∫⁻ q in Ioc a b, ENNReal.ofReal (Φ t * D (q * Φ t) / t) := by
    intro t ht
    rw [upper_tail_integral p (a * Φ t) (b * Φ t)]
    have hsub : ∫ z in (a * Φ t)..(b * Φ t), D z = Φ t * ∫ q in a..b, D (q * Φ t) := by
      rcases eq_or_lt_of_le (hΦ t) with h0 | hpos
      · rw [← h0]; simp
      · rw [intervalIntegral.integral_comp_mul_right D (ne_of_gt hpos), smul_eq_mul]
        field_simp
    have hii : IntervalIntegrable (fun q => D (q * Φ t)) volume a b := by
      apply AntitoneOn.intervalIntegrable
      intro x _ y _ hxy
      exact hDanti (mul_le_mul_of_nonneg_right hxy (hΦ t))
    have hcomb : Φ t * (∫ q in a..b, D (q * Φ t)) / t = ∫ q in a..b, Φ t * D (q * Φ t) / t := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
    rw [hsub, hcomb, intervalIntegral.integral_of_le hab]
    apply ofReal_integral_eq_lintegral_ofReal
    · have := ((hii.const_mul (Φ t)).div_const t)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 this
    · filter_upwards with q
      exact div_nonneg (mul_nonneg (hΦ t) (hDnn _)) (le_of_lt ht)
  rw [setLIntegral_congr_fun measurableSet_Ioi (fun t ht => hpt t ht)]
  have hmeas : Measurable (Function.uncurry fun (t q : ℝ) =>
      ENNReal.ofReal (Φ t * D (q * Φ t) / t)) := by
    apply Measurable.ennreal_ofReal
    exact ((hΦm.comp measurable_fst).mul (hDm.comp (measurable_snd.mul
      (hΦm.comp measurable_fst)))).div measurable_fst
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro q hq
  have hq0 : 0 < q := lt_of_lt_of_le ha (le_of_lt hq.1)
  dsimp only
  rw [← lintegral_const_mul _ (by
    apply Measurable.ennreal_ofReal
    exact (((measurable_const.mul hΦm).mul (hDm.comp (measurable_const.mul hΦm))).div measurable_id))]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [hD]
  field_simp
