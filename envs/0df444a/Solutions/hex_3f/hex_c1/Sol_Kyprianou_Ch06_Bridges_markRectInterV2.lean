-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markRectInterV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T09:35:58.986871+00:00
-- url     : https://prove2.me/submissions/278fad67-fa42-4f89-afaa-dca47aa65f5f

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (s1 s2 : Set NNReal) (m1 m2 : Set ExcursionMarkV2) :
    ({a : NNReal × ExcursionMarkV2 | a.1 ∈ s1 ∧ a.2 ∈ m1} ∩ {a : NNReal × ExcursionMarkV2 | a.1 ∈ s2 ∧ a.2 ∈ m2}) = {a : NNReal × ExcursionMarkV2 | a.1 ∈ s1 ∩ s2 ∧ a.2 ∈ m1 ∩ m2} := by
  ext a
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  tauto
