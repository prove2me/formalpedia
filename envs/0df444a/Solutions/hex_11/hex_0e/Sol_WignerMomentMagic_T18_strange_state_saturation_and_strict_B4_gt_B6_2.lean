-- Prove2me | solution 2 for WignerMomentMagic.T18_strange_state_saturation_and_strict_B4_gt_B6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:45:33.176743+00:00
-- url     : https://prove2.me/submissions/18646d27-54fa-496f-b3d4-b21f43f14b88

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem solution :
    sumRaw strange_d3 = 18 ∧
    sumNeg strange_d3 = 6 ∧
    sumPow 3 strange_d3 = 0 ∧
    sumXPolySq [-3, 1] strange_d3 + 81 * sumNeg strange_d3 = 0 ∧
    sumPow 4 strange_d3 * sumPow 4 strange_d3 < sumPow 2 strange_d3 * sumPow 6 strange_d3 := by
  decide
