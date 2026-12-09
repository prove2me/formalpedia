-- Prove2me | solution 1 for NDLSpread.exact_3m_family_quadratic_convergence
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:16:49.952635+00:00
-- url     : https://prove2.me/submissions/518bf523-2d09-4579-927f-efca21c2e7f2

import Definitions.hex_93.hex_38.Def_NDLSpreadAndKyFanCore_931ARP

open NDLSpread

theorem solution (m : Int) :
    2 * (5 * m * (2 * m - 1) - 2 * m * (3 * m - 1)) + 1 = (4 * m - 1) * (2 * m - 1) := by
  have e1 : 5 * m * (2 * m - 1) = 10 * (m * m) - 5 * m := by
    rw [Int.mul_sub, Int.mul_one, Int.mul_assoc 5 m (2 * m), Int.mul_left_comm m 2 m, ← Int.mul_assoc 5 2 (m * m)]
    rfl
  have e2 : 2 * m * (3 * m - 1) = 6 * (m * m) - 2 * m := by
    rw [Int.mul_sub, Int.mul_one, Int.mul_assoc 2 m (3 * m), Int.mul_left_comm m 3 m, ← Int.mul_assoc 2 3 (m * m)]
    rfl
  have e3 : (4 * m - 1) * (2 * m - 1) = 8 * (m * m) - 6 * m + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    have c1 : 4 * m * (2 * m) = 8 * (m * m) := by
      rw [Int.mul_assoc 4 m (2 * m), Int.mul_left_comm m 2 m, ← Int.mul_assoc 4 2 (m * m)]; rfl
    rw [c1]; omega
  rw [e1, e2, e3]
  omega
