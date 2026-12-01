-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.renewalGeometricMeanIdentityV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:40:03.781858+00:00
-- url     : https://prove2.me/submissions/9111dd40-d64c-47d7-ab1e-af3f4b78912e

import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Basic
open Filter Topology
open scoped NNReal ENNReal

theorem solution
    (q : Real) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun i : Nat => q ^ i) ∧ ∑' i : Nat, q ^ i = 1 / (1 - q) := by
  refine ⟨summable_geometric_of_lt_one hq0 hq1, ?_⟩
  rw [one_div]
  exact tsum_geometric_of_lt_one hq0 hq1
