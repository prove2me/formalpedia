-- Prove2me | solution 1 for RechtReComplete45.c4_exact_n6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:57:25.270173+00:00
-- url     : https://prove2.me/submissions/980e637b-f4ad-424b-a1c2-88e12d6f7bc0

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45

theorem solution : c4Num 6 * 625 = 343 * c4Den 6 := by decide
