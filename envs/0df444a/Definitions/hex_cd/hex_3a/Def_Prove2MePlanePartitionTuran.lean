-- Prove2me | Definitions.hex_cd.hex_3a.Def_Prove2MePlanePartitionTuran
-- name    : Prove2MePlanePartitionTuran
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:15.136873+00:00
-- url     : https://prove2.me/theorems/cd3a944b-639a-556e-a1bd-cf733e18fc74
-- title:
--   Strict Turán inequalities for plane-partition polynomials — definitions
-- statement:
--   The coefficient at zero is one. At every positive index n, divide x times the sum of the preceding coefficients weighted by the sum of squared divisors of k, for k=1 through n, by n. This is the coefficient recurrence of the original exponential series.
-- source:
--   Heim, Neuhauser and Tröger, Inequalities for Plane Partitions, Conjecture 2, https://doi.org/10.1007/s00026-022-00604-4

import Mathlib

namespace Prove2MePlanePartitionTuran

open scoped BigOperators

noncomputable def coefficient (x : ℝ) (n : ℕ) : ℝ := by
  classical
  exact Nat.strongRecOn n (fun m prev =>
    if h : m = 0 then 1 else
      x / (m : ℝ) * ∑ k : Fin m, prev (m-1-k.val) (by omega) *
        (∑ d ∈ (k.val+1).divisors, ((d : ℝ)^2)))

end Prove2MePlanePartitionTuran


