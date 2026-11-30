-- Prove2me | solution 1 for MultiAccessLogspace.Halting.theorem_4_1_threshold
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:46:58.40053+00:00
-- url     : https://prove2.me/submissions/a210d065-e474-4a81-844d-c749a4deefea

import Mathlib

theorem solution (n S N c : ℕ) (hn : 1 ≤ n) (hN : 0 < N)
    (hdev : |(S : ℝ) / N - (c : ℝ) / 2 ^ n| ≤ (2 : ℝ)⁻¹ ^ (n + 2)) :
    (2 ^ (n - 1) ≤ c → (2 ^ (n + 1) - 1) * N ≤ 2 ^ (n + 2) * S) ∧
    (c ≤ 2 ^ (n - 1) - 1 → 2 ^ (n + 2) * S < (2 ^ (n + 1) - 1) * N) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : (0 : ℝ) < 2 ^ (m + 1) := by positivity
  have hpow : (2 : ℝ)⁻¹ ^ (m + 1 + 2) = 1 / (4 * 2 ^ (m + 1)) := by
    rw [inv_pow, pow_add]; ring
  rw [hpow, abs_le] at hdev
  obtain ⟨hlo, hhi⟩ := hdev
  have hone : 1 ≤ 2 ^ (m + 1 + 1) := Nat.one_le_two_pow
  constructor
  · intro hc
    have hcr : (2 : ℝ) ^ m ≤ c := by exact_mod_cast hc
    -- S/N ≥ c/2^(m+1) - 1/(4·2^(m+1))
    have key : ((2 : ℝ) ^ (m + 1 + 1) - 1) * N ≤ 2 ^ (m + 1 + 2) * S := by
      have h1 : (c : ℝ) / 2 ^ (m + 1) - 1 / (4 * 2 ^ (m + 1)) ≤ S / N := by linarith
      rw [div_sub_div _ _ (ne_of_gt h2) (by positivity), div_le_div_iff₀ (by positivity) hNr] at h1
      have e : (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m := by ring
      rw [e] at h1
      have e2 : (2 : ℝ) ^ (m + 1 + 1) = 4 * 2 ^ m := by ring
      have e3 : (2 : ℝ) ^ (m + 1 + 2) = 8 * 2 ^ m := by ring
      rw [e2, e3]
      have hm : (0 : ℝ) < 2 ^ m := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hcr hNr.le]
    have : ((2 ^ (m + 1 + 1) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (m + 1 + 1) - 1 := by
      rw [Nat.cast_sub hone]; simp
    exact_mod_cast (show (((2 ^ (m + 1 + 1) - 1) * N : ℕ) : ℝ) ≤ ((2 ^ (m + 1 + 2) * S : ℕ) : ℝ) by
      push_cast [Nat.cast_sub hone]; exact key)
  · intro hc
    have hc1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hcr : (c : ℝ) ≤ 2 ^ m - 1 := by
      have : ((2 ^ m - 1 : ℕ) : ℝ) = (2 : ℝ) ^ m - 1 := by rw [Nat.cast_sub hc1]; simp
      rw [← this]; exact_mod_cast hc
    have key : (2 : ℝ) ^ (m + 1 + 2) * S < (2 ^ (m + 1 + 1) - 1) * N := by
      have h1 : (S : ℝ) / N ≤ c / 2 ^ (m + 1) + 1 / (4 * 2 ^ (m + 1)) := by linarith
      rw [div_add_div _ _ (ne_of_gt h2) (by positivity), div_le_div_iff₀ hNr (by positivity)] at h1
      have e : (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m := by ring
      rw [e] at h1
      have e2 : (2 : ℝ) ^ (m + 1 + 1) = 4 * 2 ^ m := by ring
      have e3 : (2 : ℝ) ^ (m + 1 + 2) = 8 * 2 ^ m := by ring
      rw [e2, e3]
      have hm : (0 : ℝ) < 2 ^ m := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hcr hNr.le, mul_pos hm hNr, mul_pos (mul_pos hm hm) hNr]
    exact_mod_cast (show (((2 ^ (m + 1 + 2) * S : ℕ) : ℝ) < (((2 ^ (m + 1 + 1) - 1) * N : ℕ) : ℝ)) by
      push_cast [Nat.cast_sub hone]; exact key)
