-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.renewalGeometricTsumMean
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T00:30:35.87653+00:00
-- url     : https://prove2.me/submissions/810d6781-42e3-4aae-b71c-85d950886670

import Mathlib
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal

theorem solution (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) : (1 - a) * ∑' i : ℕ, a ^ i = 1 := by
  rw [tsum_geometric_of_lt_one ha0 ha1]; field_simp [show (1 - a) ≠ 0 by linarith]
