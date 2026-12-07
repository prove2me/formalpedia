-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailShiftMapMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:42:44.950606+00:00
-- url     : https://prove2.me/submissions/bd8a9638-6ec7-4198-8c51-2a0449e2a8ff

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set
theorem solution
    (s : NNReal) :
    Measurable (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
