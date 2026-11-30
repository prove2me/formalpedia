-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_5_2_multiplicities
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:08:05.432821+00:00
-- url     : https://prove2.me/submissions/56a45afd-ec50-457c-8988-c93f42627788

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset

theorem solution {C : Type} [Fintype C] (ch u v : C → ℤ) (d : ℤ)
    (hv : ∀ c, 0 < v c) (hv0 : ∑ c, v c * ch c = 0) (hu : ∑ c, u c * ch c = d) :
    ∃ k : ℕ, (∀ c, 0 ≤ u c + k * v c ∧ 0 ≤ -u c + k * v c) ∧
      ∑ c, (u c + k * v c) * ch c = d ∧ ∑ c, (-u c + k * v c) * ch c = -d := by
  refine ⟨(∑ c, |u c|).toNat, ?_, ?_, ?_⟩
  · intro c
    have hle : |u c| ≤ ∑ c, |u c| :=
      single_le_sum (f := fun c => |u c|) (fun i _ => abs_nonneg _) (mem_univ c)
    have hnn : 0 ≤ ∑ c, |u c| := sum_nonneg (fun i _ => abs_nonneg _)
    have hk : (((∑ c, |u c|).toNat : ℕ) : ℤ) = ∑ c, |u c| := Int.toNat_of_nonneg hnn
    rw [hk]
    have h1 : ∑ c, |u c| ≤ (∑ c, |u c|) * v c := by
      have := hv c; nlinarith
    constructor
    · have := neg_abs_le (u c); linarith
    · have := le_abs_self (u c); linarith
  · simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum, hv0, hu, mul_zero, add_zero]
  · simp only [add_mul, neg_mul, sum_add_distrib, sum_neg_distrib, mul_assoc, ← mul_sum, hv0, hu,
      mul_zero, add_zero]
