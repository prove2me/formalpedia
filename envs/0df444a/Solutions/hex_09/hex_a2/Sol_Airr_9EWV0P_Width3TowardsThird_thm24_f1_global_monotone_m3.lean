-- Prove2me | solution 1 for Airr_9EWV0P.Width3TowardsThird.thm24_f1_global_monotone_m3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:28:16.984775+00:00
-- url     : https://prove2.me/submissions/b4575e64-b254-4d35-ab7e-eb3ea1fc5e94

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem solution (M S A1 A2 : Int)
    (hSM : S ≤ M) (h12 : A1 ≤ A2) (h2S : A2 ≤ S) :
    3 * M * A1 + 3 * A1 * (S - A1) ≤ 3 * M * A2 + 3 * A2 * (S - A2) := by
  have hsq : (A2 - A1) * (M + S - A1 - A2)
      = (M * A2 + A2 * S - A2 * A2) - (M * A1 + A1 * S - A1 * A1) := by
    rw [Int.sub_mul]
    have hl : A2 * (M + S - A1 - A2) = M * A2 + A2 * S - A2 * A1 - A2 * A2 := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_comm A2 M]
    have hr : A1 * (M + S - A1 - A2) = M * A1 + A1 * S - A1 * A1 - A1 * A2 := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_comm A1 M]
    rw [hl, hr, Int.mul_comm A2 A1]; omega
  have e2 : 3 * M * A2 + 3 * A2 * (S - A2) = 3 * (M * A2 + A2 * S - A2 * A2) := by
    rw [Int.mul_assoc 3 M A2, Int.mul_assoc 3 A2 (S - A2), Int.mul_sub A2 S A2]; omega
  have e1 : 3 * M * A1 + 3 * A1 * (S - A1) = 3 * (M * A1 + A1 * S - A1 * A1) := by
    rw [Int.mul_assoc 3 M A1, Int.mul_assoc 3 A1 (S - A1), Int.mul_sub A1 S A1]; omega
  have hpos : 0 ≤ (A2 - A1) * (M + S - A1 - A2) :=
    Int.mul_nonneg (by omega) (by omega)
  omega
