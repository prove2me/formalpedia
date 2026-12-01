-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.residualCoeffNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:55:49.927042+00:00
-- url     : https://prove2.me/submissions/08b93314-d3d6-41ee-b6f1-033b215b2daa

import Mathlib
set_option autoImplicit false
theorem solution
    {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (a b : NNReal) (E : Set α) : 0 ≤ ((a : Real) + b) * μ.real E := by
  apply mul_nonneg
  · positivity
  · exact MeasureTheory.measureReal_nonneg
