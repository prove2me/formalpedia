-- Prove2me | solution 2 for RechtReHigherDegrees.degree7_certificate_and_block_census
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:32:34.897286+00:00
-- url     : https://prove2.me/submissions/2bedf1f3-290c-43b7-a415-9aa677e249b3

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem solution :
    -- 12 active Specht blocks (anti3 omitted): total symmetric variables = 996 (LOWER) / 973 (UPPER)
    (9 : Int) * 10 / 2 + 23 * 24 / 2 + 14 * 15 / 2 + 28 * 29 / 2 +
    7 * 8 / 2 + 10 * 11 / 2 + 7 * 8 / 2 + 9 * 10 / 2 + 1 + 1 + 3 + 3 = 996 ∧
    (996 : Int) - 23 = 973 ∧
    -- Degree 6: 10 finite integers {8..17} x 2 + (6,7) UPPER = 21 certs; Zhong tail n >= 18
    (10 : Int) * 2 + 1 = 21 ∧
    -- Degree 7: 21 finite integers {11..31} x 2 + (7,9),(7,10) UPPER = 44 certs; Zhong tail n >= 32
    (21 : Int) * 2 + 2 = 44 ∧
    (21 : Int) + 44 = 65 := by decide
