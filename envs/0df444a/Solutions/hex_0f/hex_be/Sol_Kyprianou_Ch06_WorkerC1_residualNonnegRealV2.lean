-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.residualNonnegRealV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T05:50:30.211276+00:00
-- url     : https://prove2.me/submissions/3e8566f9-d92b-4a41-bb06-f03143014387

import Mathlib
set_option autoImplicit false
theorem solution
    {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (a b : NNReal) (E : Set α) : 0 ≤ ((a : Real) + b) * μ.real E := by
  apply mul_nonneg
  · positivity
  · exact MeasureTheory.measureReal_nonneg
