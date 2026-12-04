-- Prove2me | solution 1 for LefebvreLemmas.ineq_central_binom_div_four_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:45:21.377481+00:00
-- url     : https://prove2.me/submissions/ad0e5930-f1a0-4d67-8747-76b314cbe0a9

import Mathlib

set_option autoImplicit false

private lemma step (m : ℕ) : ((m + 1).centralBinom : ℝ) / 4 ^ (m + 1) =
    (m.centralBinom : ℝ) / 4 ^ m * ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) := by
  have hrec : ((m : ℝ) + 1) * ((m + 1).centralBinom : ℝ) =
      2 * (2 * (m : ℝ) + 1) * (m.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hc : ((m + 1).centralBinom : ℝ) = 2 * (2 * (m : ℝ) + 1) * (m.centralBinom : ℝ) / ((m : ℝ) + 1) := by
    rw [eq_div_iff hm.ne']
    linarith
  rw [hc, pow_succ]
  field_simp
  ring

private lemma sq_bound (n : ℕ) : ((n.centralBinom : ℝ) / 4 ^ n) ^ 2 * (3 * (n : ℝ) + 1) ≤ 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [step m]
    set P := (m.centralBinom : ℝ) / 4 ^ m with hP
    have hr : ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 * (3 * (m : ℝ) + 4) ≤ 3 * (m : ℝ) + 1 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    calc (P * ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2))) ^ 2 * (3 * ((m + 1 : ℕ) : ℝ) + 1)
        = P ^ 2 * (((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 * (3 * (m : ℝ) + 4)) := by
          push_cast; ring
      _ ≤ P ^ 2 * (3 * (m : ℝ) + 1) := mul_le_mul_of_nonneg_left hr (sq_nonneg _)
      _ ≤ 1 := by linarith

theorem solution (n : ℕ) :
    (n.centralBinom : ℝ) / 4 ^ n ≤ 1 / Real.sqrt (3 * (n : ℝ) + 1) := by
  have h := sq_bound n
  have hP0 : 0 ≤ (n.centralBinom : ℝ) / 4 ^ n := by positivity
  rw [← pow_le_pow_iff_left₀ hP0 (by positivity) two_ne_zero, one_div, inv_pow,
    Real.sq_sqrt (by positivity), ← one_div, le_div_iff₀ (by positivity)]
  exact h
