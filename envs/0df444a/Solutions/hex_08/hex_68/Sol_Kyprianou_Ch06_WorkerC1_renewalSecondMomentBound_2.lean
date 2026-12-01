-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.renewalSecondMomentBound
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T00:30:34.433907+00:00
-- url     : https://prove2.me/submissions/914a2373-0276-4b33-9514-3c1971c702ec

import Mathlib
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal

theorem solution (q r : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hr0 : 0 ≤ r) (hr : r ≤ q) : (1 - q) * (1 + q) / (1 - r) ≤ 2 := by
  rw [div_le_iff₀ (by linarith)]; nlinarith
