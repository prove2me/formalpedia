-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.infiniteLifetimeSetMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:43:49.516598+00:00
-- url     : https://prove2.me/submissions/1da22db4-37ee-4c32-b07b-2f2c62026946

import Mathlib
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06
theorem solution
    (h : Measurable Kyprianou.Ch06.excursionLifetimeV2) : MeasurableSet {z : Kyprianou.Ch06.ExcursionMarkV2 | Kyprianou.Ch06.excursionLifetimeV2 z = Top.top} := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
