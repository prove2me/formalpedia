-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailRestrictEmptyEqV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:31:00.96763+00:00
-- url     : https://prove2.me/submissions/e2f48b9c-7543-4847-946a-0b51680c7ff7

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set
theorem solution
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) :
    ((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}) ∅ = 0) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
