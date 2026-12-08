-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailLabelGtMeasurableSetV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:14:00.663729+00:00
-- url     : https://prove2.me/submissions/aa43fce4-a498-475b-b391-8668b9cc7783

import Mathlib
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06
theorem solution
    (s : NNReal) : MeasurableSet {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1} := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold Kyprianou.Ch06.ExcursionMarkV2; first | fun_prop | continuity | measurability | simp_all | aesop)
