-- Prove2me | solution 2 for RechtReComplete45.counterexample_5_5_violates_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:29:21.50997+00:00
-- url     : https://prove2.me/submissions/157ac88d-3a40-46be-9f15-a3452425d95e

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45

theorem solution :
    f55Num 7 25 < -f55Den 25 := by decide
