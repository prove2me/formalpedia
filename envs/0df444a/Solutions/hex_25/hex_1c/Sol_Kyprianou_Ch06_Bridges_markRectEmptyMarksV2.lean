-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markRectEmptyMarksV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T09:55:11.319173+00:00
-- url     : https://prove2.me/submissions/140f35ab-b505-43ea-a4b7-1c586bb78a23

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (s : Set NNReal) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ s ∧ a.2 ∈ (∅ : Set ExcursionMarkV2)} = ∅ := by
  ext a
  simp
