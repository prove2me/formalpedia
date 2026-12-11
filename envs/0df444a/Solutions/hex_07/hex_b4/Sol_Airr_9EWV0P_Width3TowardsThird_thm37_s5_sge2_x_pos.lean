-- Prove2me | solution 1 for Airr_9EWV0P.Width3TowardsThird.thm37_s5_sge2_x_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:32:38.219543+00:00
-- url     : https://prove2.me/submissions/57dcd80a-4cf8-4365-a174-b78d47120856

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem solution (z y : Int) (hz : 0 ≤ z) (hz4 : 4 * z ≤ 12) (hy : 0 ≤ y) (hy3 : 3 * y ≤ 12) :
    5 ≤ 12 - z - y := by omega
