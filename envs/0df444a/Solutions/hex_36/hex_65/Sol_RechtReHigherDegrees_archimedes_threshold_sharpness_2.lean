-- Prove2me | solution 2 for RechtReHigherDegrees.archimedes_threshold_sharpness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:32:23.515888+00:00
-- url     : https://prove2.me/submissions/5ad78d4b-2bd4-4c00-8883-94d14f0ee8a3

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem solution :
    (2 : Int) * 7 * 7 * 4 < 22 * 22 ∧ 22 * 22 < 2 * 7 * 7 * 5 ∧
    (7 : Int) * 7 * 19 < 2 * 22 * 22 ∧ 2 * 22 * 22 < 7 * 7 * 20 := by decide
