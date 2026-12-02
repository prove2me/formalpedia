-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorTailRestrictAddV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T09:25:43.896177+00:00
-- url     : https://prove2.me/submissions/76b21568-1e87-4ea0-867e-9b6aa60a87ce

import Mathlib
open Set MeasureTheory
open scoped NNReal ENNReal
noncomputable section

theorem solution
    (mu : Measure (NNReal × Nat)) (s : NNReal)
    (hs : MeasurableSet {a : NNReal × Nat | a.1 <= s}) :
    mu.restrict {a : NNReal × Nat | a.1 <= s} + mu.restrict {a : NNReal × Nat | s < a.1} = mu := by
  have hcompl : {a : NNReal × Nat | s < a.1} = {a : NNReal × Nat | a.1 <= s}ᶜ := by
    ext a
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
  rw [hcompl, MeasureTheory.Measure.restrict_add_restrict_compl hs]
