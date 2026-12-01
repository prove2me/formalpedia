-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.renewalSecondMomentBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:21:02.477912+00:00
-- url     : https://prove2.me/submissions/ab0100a4-74db-4d62-baff-0c6a583b3044

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
open Filter Topology

theorem solution (q r : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hr0 : 0 ≤ r) (hr : r ≤ q) :
    (1 - q) * (1 + q) / (1 - r) ≤ 2 := by
  have hr0' : 0 ≤ r := hr0
  have hqr : 1 - q ≤ 1 - r := by linarith
  have hpos : 0 < 1 - r := by linarith
  have h1q : 0 ≤ 1 - q := by linarith
  have hle : (1 - q) * (1 + q) ≤ 2 * (1 - r) := by nlinarith [hq0, hq1, hr0', hr, hpos, hqr]
  have h := (div_le_iff₀ hpos).mpr hle
  linarith [h]
