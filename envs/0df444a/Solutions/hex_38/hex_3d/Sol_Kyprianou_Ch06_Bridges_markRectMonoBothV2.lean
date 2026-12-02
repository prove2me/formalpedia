-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markRectMonoBothV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T10:14:31.762284+00:00
-- url     : https://prove2.me/submissions/46a403ba-c943-4546-941a-1464006d1ae5

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (L1 L2 : Set NNReal) (m1 m2 : Set ExcursionMarkV2)
    (hL : L1 ⊆ L2) (hm : m1 ⊆ m2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m1} ⊆
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m2} := by
  intro a ha
  simp only [Set.mem_ofPred_eq] at ha ⊢
  exact ⟨hL ha.1, hm ha.2⟩
