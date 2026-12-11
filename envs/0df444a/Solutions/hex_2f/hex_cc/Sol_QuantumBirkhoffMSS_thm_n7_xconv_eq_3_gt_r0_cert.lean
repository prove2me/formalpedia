-- Prove2me | solution 1 for QuantumBirkhoffMSS.thm_n7_xconv_eq_3_gt_r0_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:43:39.674869+00:00
-- url     : https://prove2.me/submissions/be53b953-6313-42d8-8824-6accf3f21e73

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem solution :
    (7 * 3 * 3 - 4 * (7 - 2) * 3 - (7 - 4) = 0) ∧
    0 < evalPolyInt [1, -49, 882, -7350, 29400, -52920, 35280, -5040] 21 ∧
    0 < evalPolyInt [7, -294, 4410, -29400, 88200, -105840, 35280] 21 ∧
    0 < evalPolyInt [42, -1470, 17640, -88200, 176400, -105840] 21 ∧
    0 < evalPolyInt [210, -5880, 52920, -176400, 176400] 21 ∧
    0 < evalPolyInt [840, -17640, 105840, -176400] 21 ∧
    0 < evalPolyInt [2520, -35280, 105840] 21 ∧
    0 < evalPolyInt [5040, -35280] 21 := by
  decide
