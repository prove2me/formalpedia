-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC.measPreimageV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:43:59.349102+00:00
-- url     : https://prove2.me/submissions/871cff3e-3150-491c-b8cf-f5698fc2fcd4

import Mathlib.MeasureTheory.MeasurableSpace.Defs
set_option autoImplicit false
theorem solution
    {Omega β : Type} [MeasurableSpace Omega] [MeasurableSpace β]
    (f : Omega → β) (hf : Measurable f)
    (s : Set β) (hs : MeasurableSet s) :
    MeasurableSet (f ⁻¹' s) := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
