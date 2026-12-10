-- Prove2me | solution 1 for RechtReHigherDegrees.refute_m5_n5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:28:12.103198+00:00
-- url     : https://prove2.me/submissions/52baea03-ea88-40ee-8f40-f6093cb7bfbf

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem solution :
    validFamily 5 2 1 ∧
    transferDen 5 5 1 > 0 ∧
    transferNum 5 5 2 1 * 16 = transferDen 5 5 1 * (-19) ∧
    transferNum 5 5 2 1 < -transferDen 5 5 1 := by
  refine ⟨by unfold validFamily; decide, by decide, by decide, by decide⟩
