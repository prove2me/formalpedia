-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.markRectEmptyMarksV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:24:00.313552+00:00
-- url     : https://prove2.me/submissions/35e33d3d-22f5-43c7-8bde-e28ee09273bb

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution
    (s : Set NNReal) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ s ∧ a.2 ∈ (∅ : Set ExcursionMarkV2)} = ∅ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
