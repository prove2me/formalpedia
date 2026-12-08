-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.labelGtSetMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:14:05.86934+00:00
-- url     : https://prove2.me/submissions/a48e2382-8bbc-4019-bdda-5b292b11bd3d

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution (s : NNReal) : MeasurableSet ({a : NNReal × ExcursionMarkV2 | s < a.1} : Set (NNReal × ExcursionMarkV2)) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold ExcursionMarkV2; first | fun_prop | continuity | measurability | simp_all | aesop)
