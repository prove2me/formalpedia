-- Prove2me | solution 1 for RechtReHigherDegrees.degree7_certificate_and_block_census
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:32:11.087728+00:00
-- url     : https://prove2.me/submissions/1e7481e7-edc4-44d7-8c5a-28923a690871

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2
theorem solution :
    (9 : Int) * 10 / 2 + 23 * 24 / 2 + 14 * 15 / 2 + 28 * 29 / 2 +
    7 * 8 / 2 + 10 * 11 / 2 + 7 * 8 / 2 + 9 * 10 / 2 + 1 + 1 + 3 + 3 = 996 ∧
    (996 : Int) - 23 = 973 ∧
    (10 : Int) * 2 + 1 = 21 ∧
    (21 : Int) * 2 + 2 = 44 ∧
    (21 : Int) + 44 = 65 := by
  decide
