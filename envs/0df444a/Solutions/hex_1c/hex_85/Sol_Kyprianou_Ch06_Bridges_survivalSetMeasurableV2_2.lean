-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.survivalSetMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:44:06.858532+00:00
-- url     : https://prove2.me/submissions/f9d97acb-578e-4025-98c9-7254facbf676

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (life : Omega → WithTop NNReal) (hLife : Measurable life)
    (s : NNReal) :
    MeasurableSet {w : Omega | (s : WithTop NNReal) < life w} := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
