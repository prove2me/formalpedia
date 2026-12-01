-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.renewalGeometricTsumMean
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:20:48.124809+00:00
-- url     : https://prove2.me/submissions/90c3a182-dcdc-4d19-9ba4-b52a963436eb

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
open Filter Topology

theorem solution (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (1 - a) * ∑' i : ℕ, a ^ i = 1 := by
  have hsum : ∑' i : ℕ, a ^ i = (1 - a)⁻¹ :=
    tsum_geometric_of_lt_one ha0 ha1
  rw [hsum]
  have hne : (1 : ℝ) - a ≠ 0 := by linarith
  field_simp
