-- Prove2me | solution 1 for KilledVonMisesBridge.T12_polynomial_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:07:45.82482+00:00
-- url     : https://prove2.me/submissions/06a04d73-380d-4a5a-9c77-384c45ccdafd

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem solution (s : Rat) :
    let sin3 := 3 * s - 4 * s * s * s
    3 * s - sin3 = 4 * s * s * s := by
  grind
