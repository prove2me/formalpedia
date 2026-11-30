-- Prove2me | solution 1 for RootFieldNumerics.factorial_half_power_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T13:55:28.572174+00:00
-- url     : https://prove2.me/submissions/ae417a44-d666-4aa9-b191-b9cce0974575

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

set_option autoImplicit false

theorem solution (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (n + 1), (if 2 ≤ k then (1 / 2 : ℝ) ^ (k - 1) / (k.factorial : ℝ) else 0) ≤
      0.3 - 0.3 * (1 / 6 : ℝ) ^ n := by
  have h : ∀ m : ℕ, (1 / 2 : ℝ) ^ (m + 1) ≤
      (1 / 4 : ℝ) * (1 / 6 : ℝ) ^ m * ((m + 2).factorial : ℝ) := by
    intro m
    induction m with
    | zero => norm_num [Nat.factorial]
    | succ m ih =>
      change (1 / 2 : ℝ) ^ ((m + 1) + 1) ≤
        (1 / 4 : ℝ) * (1 / 6 : ℝ) ^ (m + 1) * (((m + 2) + 1).factorial : ℝ)
      rw [pow_succ (1 / 2 : ℝ) (m + 1), pow_succ (1 / 6 : ℝ) m,
        Nat.factorial_succ (m + 2), Nat.cast_mul]
      have hm : (3 : ℝ) ≤ ((m + 2 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 3 ≤ m + 2 + 1 by omega)
      have hp : 0 ≤ (1 / 6 : ℝ) ^ m * ((m + 2).factorial : ℝ) := by positivity
      nlinarith only [ih, mul_nonneg (sub_nonneg.mpr hm) hp]
  induction n with
  | zero =>
    have hs : Finset.Icc (1 : ℕ) 1 = {1} := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_singleton] <;> omega
    norm_num [hs]
  | succ n ih =>
    have hs : Finset.Icc 1 (n.succ + 1) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert] <;> omega
    have hnot : n + 2 ∉ Finset.Icc 1 (n + 1) := by
      simp only [Finset.mem_Icc] <;> omega
    have hf : 0 < ((n + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (n + 2)
    have ht := (div_le_iff₀ hf).2 (h n)
    have hn : 2 ≤ n + 2 := by omega
    rw [hs, Finset.sum_insert hnot]
    simp only [if_pos hn, show n + 2 - 1 = n + 1 by omega]
    calc
      _ ≤ (1 / 4 : ℝ) * (1 / 6 : ℝ) ^ n + (0.3 - 0.3 * (1 / 6 : ℝ) ^ n) :=
        add_le_add ht ih
      _ = _ := by
        rw [pow_succ (1 / 6 : ℝ) n]
        norm_num <;> ring
