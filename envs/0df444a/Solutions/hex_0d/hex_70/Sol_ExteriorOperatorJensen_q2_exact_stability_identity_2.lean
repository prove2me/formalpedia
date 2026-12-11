-- Prove2me | solution 2 for ExteriorOperatorJensen.q2_exact_stability_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:09:03.78927+00:00
-- url     : https://prove2.me/submissions/2e00b3f0-bc4e-4c96-9d76-bc8613a496ae

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution (e : Int) :
    (1 + 2 * e) * (1 - 2 * e) + (1 - 2 * e) * (1 + 2 * e)
    + 2 * (4 * (e * e)) = 2 + 0 := by
  have h1 : (1 + 2 * e) * (1 - 2 * e) = 1 - 4 * (e * e) := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
    have c1 : 2 * e * (2 * e) = 4 * (e * e) := by
      rw [Int.mul_assoc, ← Int.mul_assoc e 2 e, Int.mul_comm e 2, Int.mul_assoc 2 e e, ← Int.mul_assoc]
      omega
    omega
  have h2 : (1 - 2 * e) * (1 + 2 * e) = 1 - 4 * (e * e) := by
    rw [Int.mul_comm]; exact h1
  omega
