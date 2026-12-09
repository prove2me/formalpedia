-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4OrderedFiniteGridSums
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:04:56.706023+00:00
-- url     : https://prove2.me/submissions/cdcb9265-c436-4a66-9b98-266ddfdd5b33

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.NNReal.Basic
import Mathlib.Tactic

open scoped NNReal BigOperators
set_option autoImplicit false

/-- At each strictly ordered finite grid node the earlier cash sum is the
corresponding prefix, while only its own dividend occurs at that node. -/
theorem solution (g : ℕ → ℝ≥0) (hg : StrictMono g) (d : ℕ → ℝ) (N : ℕ) :
    ∀ k < N,
    ((∑ j : Fin N, if g j < g k then d j else 0) = ∑ j ∈ Finset.range k, d j) ∧
    ((∑ j : Fin N, if g j = g k then d j else 0) = d k) := by
  intro k hk
  constructor
  · have H (j : Fin N) : (if g j < g k then d j else 0) =
        if (j:ℕ) < k then d j else 0 := by
      exact if_congr (hg.lt_iff_lt) rfl rfl
    simp_rw [H]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if j < k then d j else 0)]
    symm
    calc
      (∑ j ∈ Finset.range k, d j) = ∑ j ∈ Finset.range k, if j < k then d j else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [if_pos (Finset.mem_range.mp hj)]
      _ = _ := Finset.sum_subset (fun j hj => Finset.mem_range.mpr
        ((Finset.mem_range.mp hj).trans hk)) (fun j _ hj => by
          simp [show ¬j < k from fun h => hj (Finset.mem_range.mpr h)])
  · let i : Fin N := ⟨k,hk⟩
    rw [Finset.sum_eq_single i]
    · simp [i]
    · intro j _ hj
      have h : g j ≠ g k := by
        intro h
        exact hj (Fin.ext (hg.injective h))
      simp [h]
    · simp
