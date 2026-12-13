-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.infiniteLifetimeSetMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:27:48.973368+00:00
-- url     : https://prove2.me/submissions/d6ce534d-3a55-4789-b819-a9901a6fd8f5

import Mathlib
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06
theorem solution
    (h : Measurable Kyprianou.Ch06.excursionLifetimeV2) : MeasurableSet {z : Kyprianou.Ch06.ExcursionMarkV2 | Kyprianou.Ch06.excursionLifetimeV2 z = Top.top} := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold Kyprianou.Ch06.ExcursionMarkV2; try unfold Kyprianou.Ch06.excursionLifetimeV2; try unfold Top.top; first | fun_prop | continuity | measurability | simp_all | aesop)
