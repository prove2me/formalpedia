-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_root_empty_rep
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T00:41:01.944739+00:00
-- url     : https://prove2.me/submissions/3a80e477-d32a-4f63-9604-f42fd0d4aa34

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
    ∀ (psi : Kyprianou.Ch10.Time → ℝ),
      ({q : Kyprianou.Ch10.Time | psi q = 0} = ∅) →
      Kyprianou.Ch10.Progeny.rightmostRoot psi = (0 : Kyprianou.Ch10.Mass) := by
  intro psi h
  classical
  have hset : ((fun q : Kyprianou.Ch10.Time => (q : Kyprianou.Ch10.Mass)) ''
      {q : Kyprianou.Ch10.Time | psi q = 0}) = (∅ : Set Kyprianou.Ch10.Mass) := by
    rw [h]
    simp
  have hs : sSup (∅ : Set Kyprianou.Ch10.Mass) = 0 := by
    apply le_antisymm
    · apply sSup_le
      intro z hz
      exact absurd hz (by simp)
    · exact zero_le
  rw [Kyprianou.Ch10.Progeny.rightmostRoot, hset, hs]
