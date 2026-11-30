-- Prove2me | solution 1 for FactorialHypergraph.sum_inv_primes_chi5_of_progressions
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:38:34.859949+00:00
-- url     : https://prove2.me/submissions/a9e8eddd-6e07-4343-8fca-6edc23411a4f

import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Theorems.hex_5f.hex_39.Thm_FactorialHypergraph_chi5_eq_one_iff

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (h : MertensProgressions) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 3 ≤ N →
      |(∑ p ∈ Finset.Icc 1 N with (Nat.Prime p ∧ chi5 p = 1), (1 : ℝ) / p)
        - Real.log (Real.log N) / 2| ≤ C := by
  classical
  obtain ⟨C1, h1⟩ := h 5 1 (by norm_num) (by decide)
  obtain ⟨C4, h4⟩ := h 5 4 (by norm_num) (by decide)
  refine ⟨|C1| + |C4|, by positivity, ?_⟩
  intro N hN
  have hsplit : (∑ p ∈ Finset.Icc 1 N with (Nat.Prime p ∧ chi5 p = 1), (1 : ℝ) / p)
      = (∑ p ∈ Finset.Icc 1 N with (Nat.Prime p ∧ p % 5 = 1 % 5), (1 : ℝ) / p)
      + (∑ p ∈ Finset.Icc 1 N with (Nat.Prime p ∧ p % 5 = 4 % 5), (1 : ℝ) / p) := by
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have hc := chi5_eq_one_iff p
    by_cases hp : Nat.Prime p
    · simp only [hp, true_and]
      norm_num
      by_cases h1' : p % 5 = 1
      · rw [if_pos (hc.mpr (Or.inl h1')), if_pos h1', if_neg (by omega)]
        ring
      · by_cases h4' : p % 5 = 4
        · rw [if_pos (hc.mpr (Or.inr h4')), if_neg h1', if_pos h4']
          ring
        · rw [if_neg (fun hcon => by rcases hc.mp hcon with h | h <;> omega), if_neg h1',
            if_neg h4']
          ring
    · simp [hp]
  have ht : (5:ℕ).totient = 4 := by decide
  have e1 := h1 N hN
  have e4 := h4 N hN
  rw [ht] at e1 e4
  rw [hsplit, abs_le]
  have hhalf : Real.log (Real.log N) / (4:ℝ) + Real.log (Real.log N) / 4
      = Real.log (Real.log N) / 2 := by ring
  constructor
  · have a1 := (abs_le.mp e1).1
    have a4 := (abs_le.mp e4).1
    have b1 : -|C1| ≤ -C1 := by simp [neg_le_neg_iff, le_abs_self]
    have b4 : -|C4| ≤ -C4 := by simp [neg_le_neg_iff, le_abs_self]
    linarith
  · have a1 := (abs_le.mp e1).2
    have a4 := (abs_le.mp e4).2
    have b1 : C1 ≤ |C1| := le_abs_self C1
    have b4 : C4 ≤ |C4| := le_abs_self C4
    linarith
end FactorialHypergraph
