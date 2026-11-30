-- Prove2me | solution 1 for FoundationsML.MultiClass.margin_cost_dyadic_scale_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:11:11.119803+00:00
-- url     : https://prove2.me/submissions/0f0d6377-da06-4e35-bbcb-04b007db6dae

import Mathlib

open Finset

theorem solution {n : ℕ} (hn : 0 < n) (L R : ℝ) (hL : 0 ≤ L) (hR : 0 ≤ R) (φ : ℝ → ℝ)
    (hφ : Antitone φ) (hφ1 : ∀ x ≤ 0, φ x = 1) (f : Fin n → ℝ) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ∃ k : ℕ, 1 ≤ k ∧ (2 : ℝ)⁻¹ ^ k < δ ∧ δ ≤ 2 * (2 : ℝ)⁻¹ ^ k ∧
      (1 / n : ℝ) * ∑ i, φ (f i / (2 : ℝ)⁻¹ ^ k) + 4 * (L * 2 ^ k) * R +
          Real.sqrt (Real.log k / n) ≤
        (1 / n : ℝ) * ∑ i, φ (f i / δ) + 8 * L / δ * R +
          Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n) := by
  -- the dyadic index with `2^{-k} < δ ≤ 2^{-k+1}`
  have hex : ∃ k : ℕ, 1 ≤ k ∧ (2 : ℝ)⁻¹ ^ k < δ := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ0 (by norm_num : (2 : ℝ)⁻¹ < 1)
    exact ⟨k + 1, by omega, lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by omega)) hk⟩
  classical
  set k := Nat.find hex with hkdef
  obtain ⟨hk1, hklt⟩ := Nat.find_spec hex
  have hkle : δ ≤ 2 * (2 : ℝ)⁻¹ ^ k := by
    by_cases h1 : k = 1
    · rw [h1]; norm_num; exact hδ1
    · have hmin := Nat.find_min hex (show k - 1 < k by omega)
      push Not at hmin
      have := hmin (by omega)
      calc δ ≤ (2 : ℝ)⁻¹ ^ (k - 1) := this
        _ = 2 * (2 : ℝ)⁻¹ ^ k := by
          rw [show k = (k - 1) + 1 from by omega, pow_succ]; simp; ring
  refine ⟨k, hk1, hklt, hkle, ?_⟩
  have hklt' : (2 : ℝ)⁻¹ ^ k < δ := hklt
  have h2k : (2 : ℝ) ^ k * δ ≤ 2 := by
    have : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by rw [← mul_pow]; norm_num
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
  have h2k' : 1 < (2 : ℝ) ^ k * δ := by
    have e : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by rw [← mul_pow]; norm_num
    have hk' : (2 : ℝ)⁻¹ ^ k < δ := hklt
    have := mul_lt_mul_of_pos_left hk' (pow_pos (by norm_num : (0 : ℝ) < 2) k)
    linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- (a) margin cost terms
  have ha : ∑ i, φ (f i / (2 : ℝ)⁻¹ ^ k) ≤ ∑ i, φ (f i / δ) := by
    refine sum_le_sum fun i _ => ?_
    rw [div_eq_mul_inv, inv_pow, inv_inv]
    rcases le_or_gt (f i) 0 with h | h
    · rw [hφ1 _ (mul_nonpos_of_nonpos_of_nonneg h (by positivity)), hφ1 _ (div_nonpos_of_nonpos_of_nonneg h hδ0.le)]
    · apply hφ
      rw [div_le_iff₀ hδ0]
      nlinarith
  -- (b) complexity terms
  have hb : 4 * (L * 2 ^ k) * R ≤ 8 * L / δ * R := by
    have : (2 : ℝ) ^ k ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; exact h2k
    have : 4 * (L * 2 ^ k) ≤ 8 * L / δ := by
      have e : 8 * L / δ = 4 * (L * (2 / δ)) := by ring
      rw [e]; gcongr
    exact mul_le_mul_of_nonneg_right this hR
  -- (c) logarithmic terms
  have hc : Real.sqrt (Real.log k / n) ≤ Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n) := by
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_right _ hn'.le
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    apply Real.log_le_log hk0
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast,
      le_div_iff₀ hδ0]
    exact h2k
  have ha' : (1 / n : ℝ) * ∑ i, φ (f i / (2 : ℝ)⁻¹ ^ k) ≤ (1 / n : ℝ) * ∑ i, φ (f i / δ) :=
    mul_le_mul_of_nonneg_left ha (by positivity)
  linarith
