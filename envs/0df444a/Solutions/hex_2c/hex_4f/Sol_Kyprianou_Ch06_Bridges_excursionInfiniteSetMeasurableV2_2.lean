-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.excursionInfiniteSetMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:43:52.286114+00:00
-- url     : https://prove2.me/submissions/8214e4bb-2946-4ee3-b1b8-04acf5044d1b

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06
theorem solution
    (hMeas : Measurable Kyprianou.Ch06.excursionLifetimeV2) :
    MeasurableSet {z : Kyprianou.Ch06.ExcursionMarkV2 | Kyprianou.Ch06.excursionLifetimeV2 z = ⊤} := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
