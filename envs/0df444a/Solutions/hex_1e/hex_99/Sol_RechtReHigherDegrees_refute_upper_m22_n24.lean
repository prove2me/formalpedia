-- Prove2me | solution 1 for RechtReHigherDegrees.refute_upper_m22_n24
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:30:42.651145+00:00
-- url     : https://prove2.me/submissions/ce3da927-8798-47fd-9e4c-30dedbd610ed

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem solution :
    validFamily 24 11 4 ∧
    transferDen 22 24 4 > 0 ∧
    transferNum 22 24 11 4 > transferDen 22 24 4 := by
  refine ⟨by unfold validFamily; decide, by decide, by decide⟩
