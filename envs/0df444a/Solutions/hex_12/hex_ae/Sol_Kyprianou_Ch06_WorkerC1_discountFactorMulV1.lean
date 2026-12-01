-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.discountFactorMulV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:41:16.16682+00:00
-- url     : https://prove2.me/submissions/eb1fbd09-2b09-4ffc-8392-08c74113c33b

import Mathlib.Analysis.SpecialFunctions.Exponential
open Filter Topology
open scoped NNReal ENNReal

theorem solution
    (s t : Real) : Real.exp (-(s + t)) = Real.exp (-s) * Real.exp (-t) := by
  rw [neg_add, Real.exp_add]
