-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.renewalMeanTsumV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T07:16:39.633877+00:00
-- url     : https://prove2.me/submissions/042e5f7d-332f-436f-806f-2795f7be72a6

import Mathlib
set_option autoImplicit false
theorem solution
    (q : Real) (hq0 : 0 ≤ q) (hq1 : q < 1) : ∑' i, q ^ i = 1 / (1 - q) := by
  have hsum : Summable (fun i : Nat => q ^ i) := by
    apply summable_geometric_of_lt_one hq0 hq1
  have hval : ∑' i, q ^ i = (1 - q)⁻¹ := by
    exact tsum_geometric_of_lt_one hq0 hq1
  rw [hval, one_div]
