-- Prove2me | solution 1 for ssc_binomial_tail
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:23.772526+00:00
-- url     : https://prove2.me/submissions/420f3f67-a536-4202-bdf7-6bd51a4184c3

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith


theorem solution (n h : ℕ) (hh : 0 < h) (hn : h ≤ n) :
    (((Finset.range (h+1)).sum (fun j => n.choose j) : ℕ) : ℝ) < (6 * n / h : ℝ)^h := by
  let x : ℝ := h / n
  have hp : (0 : ℝ) < h := by exact_mod_cast hh
  have np : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hh hn)
  have xp : 0 < x := div_pos hp np
  have x1 : x ≤ 1 := (div_le_one np).mpr (by exact_mod_cast hn)
  have support : Finset.range (h+1) ⊆ Finset.range (n+1) :=
    Finset.range_mono (Nat.succ_le_succ hn)
  have bound : ((Finset.range (h+1)).sum (fun j => (n.choose j : ℝ))) * x^h ≤ (x+1)^n := by
    rw [Finset.sum_mul, add_pow]
    simp only [one_pow, mul_one]
    calc
      _ ≤ (Finset.range (h+1)).sum (fun j => x^j * (n.choose j : ℝ)) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [mul_comm (n.choose j : ℝ)]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one xp.le x1 (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (by positivity)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg support (fun _ _ _ => by positivity)
  have analytic : (x + 1)^n ≤ (Real.exp 1)^h := by
    calc
      _ ≤ (Real.exp x)^n := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) _
      _ = (Real.exp 1)^h := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1
        dsimp [x]
        field_simp
  have strict : (Real.exp 1)^h < (6 : ℝ)^h :=
    pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_three]) (Real.exp_pos _).le hh.ne'
  have target : (6 * n / h : ℝ) = 6 / x := by
    dsimp [x]
    field_simp
  rw [target, div_pow]
  apply (lt_div_iff₀ (pow_pos xp h)).2
  push_cast
  exact lt_of_le_of_lt (bound.trans analytic) strict
