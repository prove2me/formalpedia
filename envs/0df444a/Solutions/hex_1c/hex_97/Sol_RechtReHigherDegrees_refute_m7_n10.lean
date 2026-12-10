-- Prove2me | solution 1 for RechtReHigherDegrees.refute_m7_n10
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:29:41.116246+00:00
-- url     : https://prove2.me/submissions/6be567f0-c4bc-4296-887a-81c039e02cd8

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem solution :
    validFamily 10 5 2 ∧
    transferDen 7 10 2 > 0 ∧
    transferNum 7 10 5 2 < -transferDen 7 10 2 := by
  refine ⟨by unfold validFamily; decide, by decide, by decide⟩
