-- Prove2me | solution 1 for OnlineMatchFrameworks.Supplement.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @DLamdata
-- created : 2026-11-30T09:16:19.485618+00:00
-- url     : https://prove2.me/submissions/64882c2a-e6f1-406e-9022-9d3366709a7b

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Finset

theorem solution (n : ℕ) (hn : 1 ≤ n) (x : ℕ → ℝ)
    (hx : ∀ θ ∈ Finset.Icc 1 n, 0 ≤ x θ) (hlast : 0 < x n) :
    1 / 2 * ∑ θ ∈ Finset.Icc 1 n, x θ ≤
      ∑ θ ∈ Finset.Icc 1 n, x θ *
        ∏ θ' ∈ Finset.Ico 1 θ,
          max (1 - x θ' / ∑ k ∈ Finset.Icc (θ' + 1) n, x k) 0 := by
  let S (a : ℕ) := ∑ k ∈ Icc a n, x k
  let f (i : ℕ) := max (1 - x i / S (i + 1)) 0
  let R (a : ℕ) := ∑ i ∈ Icc a n, x i * ∏ j ∈ Ico a i, f j
  have peel (a : ℕ) (ha : a ≤ n) (g : ℕ → ℝ) :
      ∑ i ∈ Icc a n, g i = g a + ∑ i ∈ Icc (a+1) n, g i := by
    have hi : Icc a n = insert a (Icc (a+1) n) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [hi, sum_insert (by simp)]
  change 1 / 2 * S 1 ≤ R 1
  apply Nat.decreasingInduction' (n := n) (m := 1) (P := fun a => 1 / 2 * S a ≤ R a) _ hn
  · simp [S, R]; linarith
  · intro a han ha ih
    have hS : S a = x a + S (a+1) := peel a han.le x
    have hR : R a = x a + f a * R (a+1) := by
      dsimp only [R]
      rw [peel a han.le, Ico_self, prod_empty, mul_one, mul_sum]
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [prod_eq_prod_Ico_succ_bot (by have := (mem_Icc.mp hi).1; omega : a < i)]
      ring
    have hx' : 0 < S (a+1) := by
      have hmem : n ∈ Icc (a+1) n := mem_Icc.mpr ⟨by omega, le_rfl⟩
      exact hlast.trans_le (single_le_sum (f := x)
        (fun k hk => hx k (mem_Icc.mpr ⟨by have := (mem_Icc.mp hk).1; omega, (mem_Icc.mp hk).2⟩)) hmem)
    have hmul := mul_le_mul_of_nonneg_left ih (le_max_right _ _ : 0 ≤ f a)
    have hclip : 1 - x a / S (a+1) ≤ f a := le_max_left _ _
    have he := mul_le_mul_of_nonneg_right hclip hx'.le
    have hid : (1 - x a / S (a+1)) * S (a+1) = S (a+1) - x a := by
      field_simp [hx'.ne']
    rw [hS, hR]
    nlinarith [hid]
