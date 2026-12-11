-- Prove2me | solution 2 for RechtReComplete45.c4_exact_n5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:56:51.74055+00:00
-- url     : https://prove2.me/submissions/89f7f1ac-f8af-47f2-b9f1-0ebf4729839a

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45

theorem solution : c4Num 5 * 248832 = 166375 * c4Den 5 := by decide
