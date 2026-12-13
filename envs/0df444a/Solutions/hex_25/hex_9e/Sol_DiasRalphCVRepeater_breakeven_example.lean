-- Prove2me | solution 1 for DiasRalphCVRepeater.breakeven_example
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-13T01:07:34.004045+00:00
-- url     : https://prove2.me/submissions/948405d1-2339-43de-9c92-9aba096f9d4f

import Mathlib

theorem w14_DiasRalphCVRepeater_breakeven_example_A (k : ℕ) :
    ((2 * (2 : ℝ) ^ k) ^ ((3 / 2 : ℝ) * Real.logb 2 ((0.9 : ℝ) ^ 4 * 0.04))) ^ 2 =
      ((0.9 : ℝ) ^ 4 * 0.04) ^ (3 * (k + 1)) := by
  have hc : (0 : ℝ) < (0.9 : ℝ) ^ 4 * 0.04 := by norm_num
  have e : (2 * (2 : ℝ) ^ k) = (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; ring
  rw [e, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have e2 : ((k + 1 : ℕ) : ℝ) * (3 / 2 * Real.logb 2 ((0.9 : ℝ) ^ 4 * 0.04)) * ((2 : ℕ) : ℝ) =
      Real.logb 2 ((0.9 : ℝ) ^ 4 * 0.04) * ((3 * (k + 1) : ℕ) : ℝ) := by
    push_cast; ring
  rw [e2, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hc,
    Real.rpow_natCast]

theorem w14_DiasRalphCVRepeater_breakeven_example_B (k : ℕ) :
    ((0.04 : ℝ) ^ ((2 : ℝ) ^ k - 1 / 2)) ^ 2 = 25 * (0.04 : ℝ) ^ (2 ^ (k + 1)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have e2 : ((2 : ℝ) ^ k - 1 / 2) * ((2 : ℕ) : ℝ) = ((2 ^ (k + 1) : ℕ) : ℝ) - 1 := by
    push_cast; ring
  rw [e2, Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_one]
  ring

theorem w14_DiasRalphCVRepeater_breakeven_example_le (a b : ℝ) (hb : 0 ≤ b)
    (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hlt; push Not at hlt; nlinarith

theorem w14_DiasRalphCVRepeater_breakeven_example_lt (a b : ℝ) (hb : 0 ≤ b)
    (h : a ^ 2 < b ^ 2) : a < b := by
  by_contra hlt; push Not at hlt; nlinarith

theorem w14_DiasRalphCVRepeater_breakeven_example_C (k : ℕ) (hk : 3 ≤ k) :
    25 * (0.04 : ℝ) ^ (2 ^ (k + 1)) < ((0.9 : ℝ) ^ 4 * 0.04) ^ (3 * (k + 1)) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (0.04 : ℝ) ^ (2 ^ (k + 1)) ≤ (0.04 : ℝ) ^ 4 := by
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (0.04 : ℝ) ^ 4 ≤ ((0.9 : ℝ) ^ 4 * 0.04) ^ 3 := by norm_num
    have h3 : (0 : ℝ) < (0.04 : ℝ) ^ (2 ^ (k + 1)) := by positivity
    have e1 : (0.04 : ℝ) ^ (2 ^ (k + 1 + 1)) =
        (0.04 : ℝ) ^ (2 ^ (k + 1)) * (0.04 : ℝ) ^ (2 ^ (k + 1)) := by
      rw [← pow_add]; congr 1; ring
    have e2 : ((0.9 : ℝ) ^ 4 * 0.04) ^ (3 * (k + 1 + 1)) =
        ((0.9 : ℝ) ^ 4 * 0.04) ^ (3 * (k + 1)) * ((0.9 : ℝ) ^ 4 * 0.04) ^ 3 := by
      rw [← pow_add]; congr 1
    rw [e1, e2]
    have h4 : (0 : ℝ) < ((0.9 : ℝ) ^ 4 * 0.04) ^ 3 := by positivity
    calc 25 * ((0.04 : ℝ) ^ (2 ^ (k + 1)) * (0.04 : ℝ) ^ (2 ^ (k + 1)))
        = (25 * (0.04 : ℝ) ^ (2 ^ (k + 1))) * (0.04 : ℝ) ^ (2 ^ (k + 1)) := by ring
      _ ≤ (25 * (0.04 : ℝ) ^ (2 ^ (k + 1))) * ((0.9 : ℝ) ^ 4 * 0.04) ^ 3 :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ < _ := mul_lt_mul_of_pos_right ih h4

theorem solution :
    (∀ k : ℕ, k ≤ 2 →
      (2 * (2 : ℝ) ^ k) ^ ((3 / 2 : ℝ) * Real.logb 2 ((0.9 : ℝ) ^ 4 * 0.04)) ≤
        (0.04 : ℝ) ^ ((2 : ℝ) ^ k - 1 / 2)) ∧
    (∀ k : ℕ, 3 ≤ k →
      (2 * (2 : ℝ) ^ k) ^ ((3 / 2 : ℝ) * Real.logb 2 ((0.9 : ℝ) ^ 4 * 0.04)) >
        (0.04 : ℝ) ^ ((2 : ℝ) ^ k - 1 / 2)) ∧
    ((2.5e-10 : ℝ) ≤ (2 * 8 : ℝ) ^ ((3 / 2 : ℝ) * Real.logb 2 ((0.9 : ℝ) ^ 4 * 0.04)) ∧
      (2 * 8 : ℝ) ^ ((3 / 2 : ℝ) * Real.logb 2 ((0.9 : ℝ) ^ 4 * 0.04)) < 3.5e-10) ∧
    ((2.5e-11 : ℝ) ≤ (0.04 : ℝ) ^ ((8 : ℝ) - 1 / 2) ∧
      (0.04 : ℝ) ^ ((8 : ℝ) - 1 / 2) < 3.5e-11) := by
  have A := w14_DiasRalphCVRepeater_breakeven_example_A
  have B := w14_DiasRalphCVRepeater_breakeven_example_B
  have e8 : (2 * 8 : ℝ) = 2 * (2 : ℝ) ^ 3 := by norm_num
  have e8' : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro k hk
    apply w14_DiasRalphCVRepeater_breakeven_example_le _ _ (by positivity)
    rw [A, B]
    interval_cases k <;> norm_num
  · intro k hk
    apply w14_DiasRalphCVRepeater_breakeven_example_lt _ _ (by positivity)
    rw [A, B]
    exact w14_DiasRalphCVRepeater_breakeven_example_C k hk
  · rw [e8]
    apply w14_DiasRalphCVRepeater_breakeven_example_le _ _ (by positivity)
    rw [A]; norm_num
  · rw [e8]
    apply w14_DiasRalphCVRepeater_breakeven_example_lt _ _ (by positivity)
    rw [A]; norm_num
  · rw [e8']
    apply w14_DiasRalphCVRepeater_breakeven_example_le _ _ (by positivity)
    rw [B]; norm_num
  · rw [e8']
    apply w14_DiasRalphCVRepeater_breakeven_example_lt _ _ (by positivity)
    rw [B]; norm_num
