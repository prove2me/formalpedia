-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Sched.threshold_over_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:49:05.21719+00:00
-- url     : https://prove2.me/submissions/0771310c-6cc2-4b92-afb9-48c913bd8a71

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

theorem solution (L : ℝ) (hL : 0 < L) (d n M l : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) (hM : n ≤ M) :
    (2 * L) / (L / (4 * d * (3 + l) * ⌈(M * d : ℝ) / n⌉₊)) =
        8 * d * (3 + l) * ⌈(M * d : ℝ) / n⌉₊ ∧
    8 * (d : ℝ) * (3 + l) * ⌈(M * d : ℝ) / n⌉₊ ≤ 16 * (3 + l) * ((M : ℝ) / n) * (d : ℝ) ^ 2 := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hMn : (n : ℝ) ≤ M := by exact_mod_cast hM
  have hx1 : 1 ≤ (M * d : ℝ) / n := by
    rw [le_div_iff₀ hnR]; nlinarith
  set t := ⌈(M * d : ℝ) / n⌉₊ with ht
  have htpos : (0:ℝ) < t := by
    have : (1:ℝ) ≤ t := le_trans hx1 (Nat.le_ceil _)
    linarith
  have htle : (t : ℝ) ≤ 2 * ((M * d : ℝ) / n) := by
    have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ (M * d : ℝ) / n by positivity)
    linarith
  constructor
  · field_simp; norm_num
  · have hl : (0:ℝ) ≤ 3 + l := by positivity
    calc 8 * (d : ℝ) * (3 + l) * t ≤ 8 * (d : ℝ) * (3 + l) * (2 * ((M * d : ℝ) / n)) := by
          gcongr
      _ = 16 * (3 + l) * ((M : ℝ) / n) * (d : ℝ) ^ 2 := by ring
