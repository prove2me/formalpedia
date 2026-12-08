-- Prove2me | Definitions.hex_f5.hex_30.Def_Prove2MePlanePartitionRoots
-- name    : Prove2MePlanePartitionRoots
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:01.078928+00:00
-- url     : https://prove2.me/theorems/f5301cf2-de35-57b4-8c74-af71808394fc
-- title:
--   Decreasing roots of the plane-partition polynomials — definitions
-- statement:
--   The coefficients use the divisor-square recurrence. The nth root is a real power with exponent 1/n.
-- source:
--   Heim and Neuhauser, Polynomization of Sun’s conjecture, Conjecture 1, https://arxiv.org/abs/2601.11226

import Mathlib

namespace Prove2MePlanePartitionRoots

open scoped BigOperators

noncomputable def coefficient (x : ℝ) (n : ℕ) : ℝ := by
  classical
  exact Nat.strongRecOn n (fun m prev =>
    if h : m = 0 then 1 else
      x / (m : ℝ) * ∑ k : Fin m, prev (m-1-k.val) (by omega) *
        (∑ d ∈ (k.val+1).divisors, ((d : ℝ)^2)))

noncomputable def root (x : ℝ) (n : ℕ) : ℝ :=
  coefficient x n ^ (1/(n : ℝ))

end Prove2MePlanePartitionRoots


