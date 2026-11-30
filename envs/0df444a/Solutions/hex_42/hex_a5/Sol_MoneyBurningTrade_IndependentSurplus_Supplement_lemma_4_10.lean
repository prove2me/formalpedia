-- Prove2me | solution 1 for MoneyBurningTrade.IndependentSurplus.Supplement.lemma_4_10
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-28T09:10:48.987464+00:00
-- url     : https://prove2.me/submissions/d1c930b0-70e0-4d97-bf18-4f92e6f3bec3

import Mathlib
import Definitions.hex_31.hex_bd.Def_MoneyBurningTrade_IndependentSurplus_Supplement_CorrelatedLaw

open MeasureTheory ProbabilityTheory

set_option autoImplicit false
open MoneyBurningTrade.IndependentSurplus MoneyBurningTrade.IndependentSurplus.Supplement

theorem solution (n : ℕ) (τ η : ℝ) (hpar : IsCorrelatedParam n τ η) :
    Integrable (fun p : ℝ × ℝ => p.1) (correlatedLaw n η) ∧
    ∫ p, p.1 ∂(correlatedLaw n η) ≤ corrC n := by
  obtain ⟨hn, -, hη0, -, hηΔ⟩ := hpar
  have hIcc : ∀ a : ℝ, volume (Set.Icc a (a + η)) ≠ 0 := by
    intro a; rw [Real.volume_Icc]; simp [hη0]
  have hIcc' : ∀ a : ℝ, volume (Set.Icc (a - η) a) ≠ 0 := by
    intro a; rw [Real.volume_Icc]; simp [hη0]
  have hSprob : ∀ i, IsProbabilityMeasure (cond volume (sellerBox n η i)) := fun i =>
    cond_isProbabilityMeasure_of_finite (by rw [sellerBox, Real.volume_Icc]; simp [hη0])
      (by rw [sellerBox, Real.volume_Icc]; simp)
  have hBprob : ∀ i, IsProbabilityMeasure (cond volume (buyerBox n η i)) := fun i =>
    cond_isProbabilityMeasure_of_finite (by rw [buyerBox, Real.volume_Icc]; simp [hη0])
      (by rw [buyerBox, Real.volume_Icc]; simp)
  have hSint : ∀ i, Integrable (fun x : ℝ => x) (cond volume (sellerBox n η i)) := by
    intro i
    rw [ProbabilityTheory.cond]
    apply Integrable.smul_measure _ (by rw [sellerBox, Real.volume_Icc]; simp [hη0])
    exact (continuous_id.integrableOn_Icc)
  have hcomp : ∀ i, Integrable (fun p : ℝ × ℝ => p.1)
      ((cond volume (sellerBox n η i)).prod (cond volume (buyerBox n η i))) := fun i =>
    (hSint i).comp_fst _
  constructor
  · unfold correlatedLaw
    apply integrable_finsetSum_measure.2
    intro i _
    exact (hcomp i).smul_measure ENNReal.ofReal_ne_top
  -- grid estimates
  set δ := corrDelta n with hδ
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hδ0 : 0 < δ := by rw [hδ]; unfold corrDelta; positivity
  have hδn : δ * n = 1 / 100 := by
    rw [hδ]; unfold corrDelta; field_simp
  have hδ1 : δ ≤ 1 / 400 := by nlinarith
  have hD : 0 < 1 - δ ^ n := by
    have : δ ^ n < 1 := pow_lt_one₀ hδ0.le (by linarith) (by omega)
    linarith
  have hkey : ∀ i ∈ Finset.Icc 2 (n - 2), 0 < corrSpread n i ∧
      (correlatedGrid n).q (i - 1) + η ≤ 3 * δ ^ 2 * corrSpread n i := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    have hq : ∀ k, k ≤ n → (correlatedGrid n).q k = (δ ^ (n - k) - δ ^ n) / (1 - δ ^ n) := by
      intro k hk; simp only [correlatedGrid]; rw [if_pos hk]
    have hΔ : corrSpread n i = δ ^ (n - i - 1) * (1 - δ ^ 2) / (1 - δ ^ n) := by
      unfold corrSpread
      rw [hq _ (by omega), hq _ (by omega)]
      have e1 : δ ^ (n - (i - 1)) = δ ^ (n - i - 1) * δ ^ 2 := by rw [← pow_add]; congr 1; omega
      have e2 : n - (i + 1) = n - i - 1 := by omega
      rw [e1, e2]; field_simp; ring
    have hpos : 0 < corrSpread n i := by
      rw [hΔ]; apply div_pos _ hD
      apply mul_pos (by positivity); nlinarith
    refine ⟨hpos, ?_⟩
    have hηi := hηΔ i hi1 hi2
    have hqi : (correlatedGrid n).q (i - 1) ≤ 2 * δ ^ 2 * corrSpread n i := by
      rw [hq _ (by omega), hΔ]
      have e1 : δ ^ (n - (i - 1)) = δ ^ (n - i - 1) * δ ^ 2 := by rw [← pow_add]; congr 1; omega
      rw [e1, mul_div_assoc', div_le_div_iff_of_pos_right hD]
      have : 0 ≤ δ ^ (n - i - 1) := by positivity
      have : 0 ≤ δ ^ n := by positivity
      have h2 : δ ^ 2 ≤ 1 / 2 := by nlinarith
      nlinarith [mul_nonneg this (sq_nonneg δ), mul_nonneg ‹0 ≤ δ ^ (n - i - 1)› (sq_nonneg δ)]
    linarith
  have hC : 0 ≤ corrC n := by
    unfold corrC
    apply div_nonneg zero_le_one
    exact Finset.sum_nonneg (fun i hi => (one_div_pos.mpr (hkey i hi).1).le)
  unfold correlatedLaw
  rw [integral_finsetSum_measure (fun i _ => (hcomp i).smul_measure ENNReal.ofReal_ne_top)]
  have hterm : ∀ i ∈ Finset.Icc 2 (n - 2),
      ∫ p : ℝ × ℝ, p.1 ∂(ENNReal.ofReal (corrC n / corrSpread n i) •
        ((cond volume (sellerBox n η i)).prod (cond volume (buyerBox n η i))))
        ≤ corrC n * (3 * δ ^ 2) := by
    intro i hi
    obtain ⟨hpos, hb⟩ := hkey i hi
    rw [integral_smul_measure, integral_fun_fst (fun x : ℝ => x)]
    have := hBprob i
    have := hSprob i
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_mul, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (div_nonneg hC hpos.le)]
    have hint : ∫ x, x ∂(cond volume (sellerBox n η i)) ≤ (correlatedGrid n).q (i - 1) + η := by
      calc ∫ x, x ∂(cond volume (sellerBox n η i))
          ≤ ∫ _x, ((correlatedGrid n).q (i - 1) + η) ∂(cond volume (sellerBox n η i)) := by
            apply integral_mono_ae (hSint i) (integrable_const _)
            filter_upwards [ae_cond_mem (measurableSet_Icc : MeasurableSet (sellerBox n η i))]
              with x hx
            exact hx.2
        _ = _ := by simp
    calc corrC n / corrSpread n i * ∫ x, x ∂(cond volume (sellerBox n η i))
        ≤ corrC n / corrSpread n i * (3 * δ ^ 2 * corrSpread n i) := by
          apply mul_le_mul_of_nonneg_left (hint.trans hb) (div_nonneg hC hpos.le)
      _ = corrC n * (3 * δ ^ 2) := by field_simp
  calc ∑ i ∈ Finset.Icc 2 (n - 2), ∫ p : ℝ × ℝ, p.1 ∂(ENNReal.ofReal (corrC n / corrSpread n i) •
        ((cond volume (sellerBox n η i)).prod (cond volume (buyerBox n η i))))
      ≤ ∑ i ∈ Finset.Icc 2 (n - 2), corrC n * (3 * δ ^ 2) := Finset.sum_le_sum hterm
    _ = (Finset.Icc 2 (n - 2)).card * (corrC n * (3 * δ ^ 2)) := by simp
    _ ≤ n * (corrC n * (3 * δ ^ 2)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (Nat.card_Icc 2 (n - 2)).le.trans (by omega)
    _ ≤ corrC n := by
        have : (n : ℝ) * (3 * δ ^ 2) ≤ 1 := by nlinarith
        nlinarith
