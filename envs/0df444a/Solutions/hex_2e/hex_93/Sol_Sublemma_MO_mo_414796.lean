-- Prove2me | solution 1 for Sublemma.MO.mo_414796
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:31:11.3798+00:00
-- url     : https://prove2.me/submissions/de59a01a-8e52-41b2-88e1-269db32a1b01

import Mathlib

set_option autoImplicit false

/-!
# The example `23^5 - 109 * 9^5 = 2` and its quality

`2 * 23 * 9 * 109 = 45126`. The bounds `1.4628 < log(23^5) / log 45126 < 1.4629` are the integer
inequalities `45126^3657 < (23^5)^2500` and `(23^5)^10000 < 45126^14629` after taking logarithms.
-/

theorem solution :
    (1 * 23 ^ 5 - 109 * 9 ^ 5 : ℤ) = 2 ∧
    (1.4628 : ℝ) < Real.log ((23 : ℝ) ^ 5) / Real.log (2 * 23 * 9 * 109 * 1) ∧
    Real.log ((23 : ℝ) ^ 5) / Real.log (2 * 23 * 9 * 109 * 1) < 1.4629 := by
  have hb : (2 : ℝ) * 23 * 9 * 109 * 1 = 45126 := by norm_num
  have hL : 0 < Real.log 45126 := Real.log_pos (by norm_num)
  have h1 : (45126 : ℝ) ^ 3657 < ((23 : ℝ) ^ 5) ^ 2500 := by
    have h : (45126 : ℕ) ^ 3657 < (23 ^ 5) ^ 2500 := by decide +kernel
    exact_mod_cast h
  have h2 : ((23 : ℝ) ^ 5) ^ 10000 < (45126 : ℝ) ^ 14629 := by
    have h : ((23 : ℕ) ^ 5) ^ 10000 < 45126 ^ 14629 := by decide +kernel
    exact_mod_cast h
  have e1 : Real.log ((45126 : ℝ) ^ 3657) = 3657 * Real.log 45126 := by
    rw [Real.log_pow]
    simp only [Nat.cast_ofNat]
  have e2 : Real.log (((23 : ℝ) ^ 5) ^ 2500) = 2500 * Real.log ((23 : ℝ) ^ 5) := by
    rw [Real.log_pow]
    simp only [Nat.cast_ofNat]
  have e3 : Real.log (((23 : ℝ) ^ 5) ^ 10000) = 10000 * Real.log ((23 : ℝ) ^ 5) := by
    rw [Real.log_pow]
    simp only [Nat.cast_ofNat]
  have e4 : Real.log ((45126 : ℝ) ^ 14629) = 14629 * Real.log 45126 := by
    rw [Real.log_pow]
    simp only [Nat.cast_ofNat]
  have l1 := Real.log_lt_log (by positivity) h1
  have l2 := Real.log_lt_log (by positivity) h2
  rw [e1, e2] at l1
  rw [e3, e4] at l2
  rw [hb]
  generalize Real.log ((23 : ℝ) ^ 5) = M at l1 l2 ⊢
  generalize Real.log (45126 : ℝ) = L at hL l1 l2 ⊢
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [lt_div_iff₀ hL, show (1.4628 : ℝ) = 3657 / 2500 by norm_num]
    linarith
  · rw [div_lt_iff₀ hL, show (1.4629 : ℝ) = 14629 / 10000 by norm_num]
    linarith
