-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.disjointPriorTailLabelsV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T09:24:03.300539+00:00
-- url     : https://prove2.me/submissions/445ef0c6-8042-47f4-aeaa-6588d3fa838b

import Mathlib
open Set
open scoped NNReal
set_option autoImplicit false

theorem solution (s : NNReal) :
    Disjoint {a : NNReal × Nat | a.1 <= s} {a : NNReal × Nat | s < a.1} := by
  rw [Set.disjoint_left]
  intro a ha hb
  simp only [Set.mem_setOf_eq] at ha hb
  exact absurd (lt_of_le_of_lt ha hb) (lt_irrefl _)
