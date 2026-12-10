-- Prove2me | solution 1 for RechtReHigherDegrees.archimedes_threshold_sharpness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:30:34.911293+00:00
-- url     : https://prove2.me/submissions/c855ed04-f8c8-4454-8aef-30503c123075

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem solution : (2 : Int) * 7 * 7 * 4 < 22 * 22 ∧ 22 * 22 < 2 * 7 * 7 * 5 ∧
    (7 : Int) * 7 * 19 < 2 * 22 * 22 ∧ 2 * 22 * 22 < 7 * 7 * 20 := by decide
