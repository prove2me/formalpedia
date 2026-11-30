-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.lepskii_rounds_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:56:17.265483+00:00
-- url     : https://prove2.me/submissions/677b9b52-17e6-4c3b-99e6-4c41763f23ee

import Mathlib
namespace QuantumOnePCA369.PauliPCA.RCaux
theorem rounds_bound (k p M : ℝ) (ℓ : ℕ) (hk : 0 < k) (hp : 0 < p) (hp2 : p ≤ 1 / 2)
    (hM : 0 ≤ M) :
    2 * M * (⌈Real.logb 2 (24 * k / (3 * k * (p ^ 2 + p / 2 ^ ℓ)))⌉₊ : ℝ) ≤
      2 * M * (((ℓ : ℝ) + 6) * Real.logb 2 (1 / p)) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h2l : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
  set r := 24 * k / (3 * k * (p ^ 2 + p / 2 ^ ℓ))
  have hr : r = 8 / (p ^ 2 + p / 2 ^ ℓ) := by
    simp only [r]; field_simp; ring
  have hq : 0 < p ^ 2 + p / 2 ^ ℓ := by positivity
  have hq1 : p ^ 2 + p / 2 ^ ℓ ≤ 1 := by
    have : p / 2 ^ ℓ ≤ p := div_le_self hp.le h2l
    nlinarith
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ hq]; linarith
  have hrle : r ≤ 2 ^ (3 + ℓ) * (1 / p) ^ 2 := by
    rw [hr, div_le_iff₀ hq]
    have hpp : 0 ≤ p / 2 ^ ℓ := by positivity
    have : p ^ 2 ≤ p ^ 2 + p / 2 ^ ℓ := by linarith
    have e : (2 : ℝ) ^ (3 + ℓ) * (1 / p) ^ 2 * p ^ 2 = 8 * 2 ^ ℓ := by
      rw [pow_add]; field_simp; norm_num
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 ^ (3 + ℓ) * (1 / p) ^ 2)]
  have hL1 : 1 ≤ Real.logb 2 (1 / p) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one,
      le_div_iff₀ hp]; linarith
  have hlogr : Real.logb 2 r ≤ (3 + ℓ) + 2 * Real.logb 2 (1 / p) := by
    calc Real.logb 2 r ≤ Real.logb 2 (2 ^ (3 + ℓ) * (1 / p) ^ 2) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) hrle
      _ = (3 + ℓ) + 2 * Real.logb 2 (1 / p) := by
          rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num)]
          push_cast; ring
  have h0 : 0 ≤ Real.logb 2 r := Real.logb_nonneg (by norm_num) hr1
  have hc := Nat.ceil_lt_add_one h0
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  nlinarith [mul_le_mul_of_nonneg_left hL1 (by linarith : (0 : ℝ) ≤ ℓ + 4)]
end QuantumOnePCA369.PauliPCA.RCaux
theorem solution :
    ∀ (k p M : ℝ) (ℓ : ℕ), 0 < k → 0 < p → p ≤ 1 / 2 → 0 ≤ M → 2 * M * (⌈Real.logb 2 (24 * k / (3 * k * (p ^ 2 + p / 2 ^ ℓ)))⌉₊ : ℝ) ≤ 2 * M * (((ℓ : ℝ) + 6) * Real.logb 2 (1 / p)) := by
  intro k p M ℓ hk hp hp2 hM
  exact QuantumOnePCA369.PauliPCA.RCaux.rounds_bound k p M ℓ hk hp hp2 hM
