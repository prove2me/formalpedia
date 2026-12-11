-- Prove2me | solution 1 for WignerMomentMagic.T18_strange_state_saturation_and_strict_B4_gt_B6
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-11T17:17:32.756105+00:00
-- url     : https://prove2.me/submissions/c0401728-e948-4d73-983c-f4f2e48dd31b

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V
import Mathlib.Tactic

open WignerMomentMagic


theorem solution :
    sumRaw strange_d3 = 18 ∧
    sumNeg strange_d3 = 6 ∧
    sumPow 3 strange_d3 = 0 ∧
    sumXPolySq [-3, 1] strange_d3 + 81 * sumNeg strange_d3 = 0 ∧
    sumPow 4 strange_d3 * sumPow 4 strange_d3 < sumPow 2 strange_d3 * sumPow 6 strange_d3 := by decide
