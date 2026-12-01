-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.measPreimageV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T05:56:31.254317+00:00
-- url     : https://prove2.me/submissions/84054c92-b55d-4402-bc21-801468a06a87

import Mathlib
set_option autoImplicit false
theorem solution
    {Omega β : Type} [MeasurableSpace Omega] [MeasurableSpace β]
    (f : Omega → β) (hf : Measurable f)
    (s : Set β) (hs : MeasurableSet s) :
    MeasurableSet (f ⁻¹' s) := by
  exact hf hs
