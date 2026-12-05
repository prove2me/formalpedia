-- Prove2me | solution 5 for WeakGoldbach.three_odd_primes_ge_10pow27
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-05T05:08:05.884853+00:00
-- url     : https://prove2.me/submissions/f44b6ee4-2536-46a6-8c41-127e003ce7a1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_d6.hex_7a.Thm_Helfgott_actual_major_arc_lower
import Theorems.hex_12.hex_6f.Thm_Helfgott_actual_minor_arc_upper_book
import Theorems.hex_c4.hex_41.Thm_Helfgott_three_odd_primes_of_tight_arcs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-
Reduction of `WeakGoldbach.three_odd_primes_ge_10pow27` to three children:

* `Helfgott.actual_major_arc_lower` (Proved)      -- sharp major-arc lower bound 1.058259
* `Helfgott.actual_minor_arc_upper_book` (Open)   -- total minor-arc mass <= 1.00948 x^2/49
* `Helfgott.three_odd_primes_of_tight_arcs` (Open)-- the arithmetic assembly step

The only new analytic input is the minor-arc bound in the book normalisation, which is
strictly weaker than the paper normalisation currently assumed by the platform node
`Helfgott.actual_minor_arc_upper` (0.97392), and which is the value actually produced by
the second-order/third-order minor-arc estimates of arXiv:1501.05438, eq. (14.49).
-/

theorem solution (n : ℕ) (hn : 10 ^ 27 ≤ n) (hodd : Odd n) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧
      Odd p ∧ Odd q ∧ Odd r ∧ n = p + q + r := by
  have hNpos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le (by norm_num : (0 : ℕ) < 10 ^ 27) hn)
  -- the Goldbach scale denominator `rho = 2 + 9/(196 sqrt (2 pi))` is at most 203/100
  have hs : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    have h4 : (2 : ℝ) ^ 2 ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
    calc (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt h4
  have hsp : (0 : ℝ) < 196 * Real.sqrt (2 * Real.pi) := by positivity
  have hden : (2 : ℝ) + 9 / (196 * Real.sqrt (2 * Real.pi)) ≤ (203 / 100 : ℝ) := by
    have h2 : 9 / (196 * Real.sqrt (2 * Real.pi)) ≤ (3 / 100 : ℝ) := by
      apply (div_le_iff₀ hsp).mpr
      nlinarith
    linarith
  have hpos9 : (0 : ℝ) ≤ 9 / (196 * Real.sqrt (2 * Real.pi)) := by positivity
  have hp : (0 : ℝ) < 2 + 9 / (196 * Real.sqrt (2 * Real.pi)) := by linarith
  have hx0 : (0 : ℝ) < Helfgott.goldbachScale n := by
    unfold Helfgott.goldbachScale
    exact div_pos hNpos hp
  -- `n <= (203/100) * goldbachScale n`, hence `goldbachScale n >= 4.9 * 10^26`
  have hrel : (n : ℝ) ≤ (203 / 100 : ℝ) * Helfgott.goldbachScale n := by
    have he : Helfgott.goldbachScale n * (2 + 9 / (196 * Real.sqrt (2 * Real.pi))) = (n : ℝ) := by
      unfold Helfgott.goldbachScale
      exact div_mul_cancel₀ _ hp.ne'
    have h := mul_le_mul_of_nonneg_left hden hx0.le
    rw [he] at h
    simpa only [mul_comm] using h
  have hnr : (10 : ℝ) ^ 27 ≤ (n : ℝ) := by exact_mod_cast hn
  have hx : (49 : ℝ) * 10 ^ 25 ≤ Helfgott.goldbachScale n := by nlinarith
  exact Helfgott.three_odd_primes_of_tight_arcs n hn hodd
    (Helfgott.actual_major_arc_lower n hn hodd)
    (Helfgott.actual_minor_arc_upper_book (Helfgott.goldbachScale n) hx)
