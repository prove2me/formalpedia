-- Prove2me | solution 1 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm53_s5_1_H0_q_elimination
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T09:04:38.758756+00:00
-- url     : https://prove2.me/submissions/5248cc55-a071-4598-8ff2-ee3ff31c9bb5

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q
theorem solution (q d z y g1 uc r : Int)
    (hq_lo : (1 - q) * (z + uc) ≤ q) (hq_hi : q ≤ d)
    (hy : 0 ≤ y) (hcore : 0 ≤ y + 2 * g1 + 3 * r) :
    y + (1 - q) * (2 * g1 - z * y + 3 * r - uc * y)
      = (1 - q) * (y + 2 * g1 + 3 * r) + (q - (1 - q) * (z + uc)) * y ∧
    (1 - d) * (y + 2 * g1 + 3 * r) ≤ y + (1 - q) * (2 * g1 - z * y + 3 * r - uc * y) := by
  have h1 := Int.mul_le_mul_of_nonneg_right (show 1 - d ≤ 1 - q by omega) hcore
  have h2 := Int.mul_nonneg (show 0 ≤ q - (1 - q) * (z + uc) by omega) hy
  exact ⟨by grind, by grind⟩
