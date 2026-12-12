-- Prove2me | solution 1 for MacWilliamsChi2Coding.cert_kl_chi2_extremal_families_binary
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:42:50.167647+00:00
-- url     : https://prove2.me/submissions/60cf1a63-7efb-421e-b1b8-954ea1ee585a

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution :
    checkDualOrthogonal 2 G_even65 G_rep61 = true ∧
    weightEnumFromGen 2 6 G_even65 = [1, 0, 15, 0, 15, 0, 1] ∧
    weightEnumFromGen 2 6 G_rep61 = [1, 0, 0, 0, 0, 0, 1] ∧
    checkMacWilliams 6 5 2 [1, 0, 15, 0, 15, 0, 1] [1, 0, 0, 0, 0, 0, 1] = true ∧
    checkChi2Parseval 6 5 2 [1, 0, 15, 0, 15, 0, 1] [1, 0, 0, 0, 0, 0, 1] = true ∧
    weightEnumFromGen 2 5 G_zero50 = [1, 0, 0, 0, 0, 0] ∧
    weightEnumFromGen 2 5 G_full55 = [1, 5, 10, 10, 5, 1] ∧
    checkMacWilliams 5 0 2 [1, 0, 0, 0, 0, 0] [1, 5, 10, 10, 5, 1] = true ∧
    checkPlessMoments 5 0 2 [1, 0, 0, 0, 0, 0] [1, 5, 10, 10, 5, 1] = true ∧
    checkChi2Parseval 5 0 2 [1, 0, 0, 0, 0, 0] [1, 5, 10, 10, 5, 1] = true := by
  decide
