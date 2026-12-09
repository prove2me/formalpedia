-- Prove2me | solution 1 for NDLSpread.circle_spread_sqrt2_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:17:07.203653+00:00
-- url     : https://prove2.me/submissions/1cca21c5-98a1-432c-85ca-054b4dc6021a

import Definitions.hex_93.hex_38.Def_NDLSpreadAndKyFanCore_931ARP
import Theorems.hex_4b.hex_80.Thm_NDLSpread_sq_nonneg_int

open NDLSpread

theorem solution (a b M : Int)
    (hcirc : a * a + b * b ≤ M * M) :
    (a + b) * (a + b) ≤ 2 * (M * M) := by
  have hid : (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a + b * b) := by
    have e1 : (a + b) * (a + b) = a * a + 2 * a * b + b * b := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a, Int.mul_assoc 2 a b]; omega
    have e2 : (a - b) * (a - b) = a * a - 2 * a * b + b * b := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a, Int.mul_assoc 2 a b]; omega
    rw [e1, e2]; omega
  have hnn : 0 ≤ (a - b) * (a - b) := sq_nonneg_int (a - b)
  omega
