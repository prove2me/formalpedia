-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailMemIffLtV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:14:18.304866+00:00
-- url     : https://prove2.me/submissions/2b8f9ddf-7621-441f-9f1e-9f4e22d1416a

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (s : NNReal) (a : NNReal × ExcursionMarkV2) :
    (a ∈ ({a : NNReal × ExcursionMarkV2 | s < a.1} : Set (NNReal × ExcursionMarkV2))) ↔ s < a.1 := by
  exact Iff.rfl
