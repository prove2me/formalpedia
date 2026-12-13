-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.excursionInfiniteSetMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:27:49.366478+00:00
-- url     : https://prove2.me/submissions/e8278102-a76a-4a5a-bd05-68a2ac4f209c

import Mathlib
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06
theorem solution
    (hMeas : Measurable Kyprianou.Ch06.excursionLifetimeV2) :
    MeasurableSet {z : Kyprianou.Ch06.ExcursionMarkV2 | Kyprianou.Ch06.excursionLifetimeV2 z = ⊤} := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold Kyprianou.Ch06.ExcursionMarkV2; try unfold Kyprianou.Ch06.excursionLifetimeV2; first | fun_prop | continuity | measurability | simp_all | aesop)
