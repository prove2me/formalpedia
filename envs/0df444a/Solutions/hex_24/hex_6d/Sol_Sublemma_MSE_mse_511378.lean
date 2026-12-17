-- Prove2me | solution 1 for Sublemma.MSE.mse_511378
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:08:14.172516+00:00
-- url     : https://prove2.me/submissions/33542d2b-156d-4a98-bbe4-d1b94b13c645

import Mathlib
import Definitions.hex_58.hex_37.Def_Sublemma_Rem_mse_511378

set_option autoImplicit false

open Problem

/-!
# `6/5 < ζ(3) < 11/9`, and no fraction with denominator at most ten equals `ζ(3)`

Lower bound: the first sixteen terms of `∑ 1/n^3` already exceed `6/5`.
Upper bound: `1/(x+3)^3 ≤ 1/(2(x+2)(x+3)) - 1/(2(x+3)(x+4))` telescopes, so every partial sum is
at most `1 + 1/8 + 1/12 = 29/24 < 11/9`.
Exclusion: `6/5` and `11/9` are Farey neighbours (`11 * 5 - 6 * 9 = 1`), so no fraction with
denominator at most ten lies strictly between them.
-/

open Problem in
theorem solution :
    (6:ℝ)/5 < zetaThree ∧ zetaThree < (11:ℝ)/9 ∧
    ∀ (a : ℤ) (b : ℕ), 0 < b → b ≤ 10 → zetaThree ≠ (a:ℝ)/b := by
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 3) := by
    have h := (Real.summable_one_div_nat_pow (p := 3)).mpr (by norm_num)
    have h2 := (summable_nat_add_iff 1).mpr h
    simpa using h2
  have hnn : ∀ n : ℕ, 0 ≤ 1 / ((n : ℝ) + 1) ^ 3 := by
    intro n
    positivity
  have hlow : (6 : ℝ) / 5 < zetaThree := by
    have hpart : (6 : ℝ) / 5 < ∑ i ∈ Finset.range 16, 1 / ((i : ℝ) + 1) ^ 3 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    have hle : ∑ i ∈ Finset.range 16, 1 / ((i : ℝ) + 1) ^ 3 ≤ zetaThree :=
      hsum.sum_le_tsum _ (fun i _ => hnn i)
    linarith
  have hx : ∀ x : ℝ, 0 ≤ x →
      1 / (x + 3) ^ 3 ≤ 1 / (2 * (x + 2) * (x + 3)) - 1 / (2 * (x + 3) * (x + 4)) := by
    intro x hx
    rw [div_sub_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (x + 3)]
  have key : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 2), 1 / ((i : ℝ) + 1) ^ 3 ≤
      29 / 24 - 1 / (2 * ((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
    intro n
    induction n with
    | zero =>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    | succ k ih =>
      have e : k + 1 + 2 = (k + 2) + 1 := by omega
      rw [e, Finset.sum_range_succ]
      have h3 := hx k (Nat.cast_nonneg k)
      have e1 : ((k + 2 : ℕ) : ℝ) + 1 = (k : ℝ) + 3 := by
        push_cast
        ring
      have e2 : ((k + 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 3 := by
        push_cast
        ring
      have e3 : ((k + 1 : ℕ) : ℝ) + 3 = (k : ℝ) + 4 := by
        push_cast
        ring
      rw [e1, e2, e3]
      linarith
  have hup : zetaThree ≤ 29 / 24 := by
    refine Real.tsum_le_of_sum_range_le hnn ?_
    intro n
    have h1 : ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ^ 3 ≤
        ∑ i ∈ Finset.range (n + 2), 1 / ((i : ℝ) + 1) ^ 3 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
        (fun i _ _ => hnn i)
    have h2 := key n
    have h3 : (0 : ℝ) ≤ 1 / (2 * ((n : ℝ) + 2) * ((n : ℝ) + 3)) := by positivity
    linarith
  refine ⟨hlow, by linarith, ?_⟩
  intro a b hb hb10 heq
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : (6 : ℝ) / 5 < (a : ℝ) / b := by
    rw [← heq]
    exact hlow
  have h2 : (a : ℝ) / b < 11 / 9 := by
    rw [← heq]
    linarith
  rw [div_lt_div_iff₀ (by norm_num) hbr] at h1
  rw [div_lt_div_iff₀ hbr (by norm_num)] at h2
  have h1z : (6 : ℤ) * b < a * 5 := by exact_mod_cast h1
  have h2z : a * 9 < (11 : ℤ) * b := by exact_mod_cast h2
  interval_cases b <;> omega
