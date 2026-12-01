-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.excursionInfiniteSetMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:33:17.67695+00:00
-- url     : https://prove2.me/submissions/e3db06fb-743a-4e2c-bfad-302ab93c7194

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution (h : Measurable excursionLifetimeV2) : MeasurableSet {z : ExcursionMarkV2 | excursionLifetimeV2 z = Top.top} := by
  exact h (MeasurableSet.singleton Top.top)
