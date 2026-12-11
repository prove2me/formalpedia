-- Prove2me | solution 1 for HodgeBraessCore.simplicial_stage_uniform_lower_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:59:01.378587+00:00
-- url     : https://prove2.me/submissions/27a84a11-9d31-44a9-a867-4177028ce318

import Definitions.hex_3e.hex_58.Def_HodgeBraessCore_8YFBTZ

open HodgeBraessCore

theorem solution (I Y A G : Int)
    (hI : Y ≤ 3 * I) (hG : 0 ≤ G) (hY : 0 ≤ Y) :
    -- Cleared by 42: 21*I + 21*A >= 21*A + Y (since 3*I >= Y => 21*I >= 7*Y >= Y)
    21 * A + Y ≤ 21 * I + 21 * A ∧
    -- Cleared by 126: 63*I + 42*(A + G) >= 2*(21*A + G + Y) = 42*A + 2*G + 2*Y
    42 * A + 2 * G + 2 * Y ≤ 63 * I + 42 * (A + G) := by
  constructor
  · omega
  · rw [Int.mul_add]; omega
