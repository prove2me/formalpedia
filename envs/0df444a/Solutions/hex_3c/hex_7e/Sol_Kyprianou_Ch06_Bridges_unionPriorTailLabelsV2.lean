-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.unionPriorTailLabelsV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T09:24:30.14954+00:00
-- url     : https://prove2.me/submissions/e4c85802-9391-40d5-a91d-b1a974f51063

import Mathlib
open Set
open scoped NNReal
set_option autoImplicit false

theorem solution (s : NNReal) :
    {a : NNReal × Nat | a.1 <= s} ∪ {a : NNReal × Nat | s < a.1} = Set.univ := by
  apply Set.eq_univ_of_forall
  intro a
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  by_cases h : a.1 <= s
  · exact Or.inl h
  · exact Or.inr (lt_of_not_ge h)
