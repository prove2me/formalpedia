-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailMemIffLtV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:34:55.314785+00:00
-- url     : https://prove2.me/submissions/2fe07d5d-234e-4fc6-bb92-1dd0dae28bb3

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution (s : NNReal) (a : NNReal × ExcursionMarkV2) : (a ∈ ({a : NNReal × ExcursionMarkV2 | s < a.1} : Set (NNReal × ExcursionMarkV2))) ↔ s < a.1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
