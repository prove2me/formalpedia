-- Prove2me | solution 1 for QuantumBirkhoffMSS.thm_n5_I1J4_convexity_failure_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:43:56.430551+00:00
-- url     : https://prove2.me/submissions/902b2421-f672-4f71-8425-a06ade7fa624

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem solution :
    evalPolyInt [1, -50, 800, -4800, 9600, -3840] 25 < 0 ∧
    0 < evalPolyInt [1, -25, 200, -600, 600, -120] 13 ∧
    0 < evalPolyInt [5, -100, 600, -1200, 600] 13 ∧
    0 < evalPolyInt [20, -300, 1200, -1200] 13 ∧
    0 < evalPolyInt [60, -600, 1200] 13 ∧
    0 < evalPolyInt [120, -600] 13 ∧
    evalPolyInt [200, -1440, 2052, -456] 5 < 0 ∧
    evalPolyInt [200, -3600, 12825, -7125] 13 < 0 ∧
    0 < 1200 * 5 - 1440 * 2 := by
  decide
