-- Prove2me | solution 1 for Airr_9EWV0P.Width3TowardsThird.thm09_s7_rc_ge_4_exact_third_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:27:20.097635+00:00
-- url     : https://prove2.me/submissions/879a57a9-4c74-41b6-a3be-10da290366a0

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem solution (q : Int) (hq0 : 0 ≤ q) (hq1 : 3 * q ≤ 1) :
    0 ≤ q * (5 - 3 * q) := by
  have h5 : 0 ≤ 5 - 3 * q := by omega
  exact Int.mul_nonneg hq0 h5
