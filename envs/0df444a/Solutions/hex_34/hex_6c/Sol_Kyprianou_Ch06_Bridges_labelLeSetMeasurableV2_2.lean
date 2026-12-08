-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.labelLeSetMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:14:05.701475+00:00
-- url     : https://prove2.me/submissions/1a0c0d02-2eca-4cfe-8a9c-c53fcfb841e6

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution (s : NNReal) : MeasurableSet ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} : Set (NNReal × ExcursionMarkV2)) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold ExcursionMarkV2; first | fun_prop | continuity | measurability | simp_all | aesop)
