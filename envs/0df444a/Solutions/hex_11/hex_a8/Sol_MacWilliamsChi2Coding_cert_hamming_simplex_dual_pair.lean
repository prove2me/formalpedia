-- Prove2me | solution 1 for MacWilliamsChi2Coding.cert_hamming_simplex_dual_pair
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:41:43.890316+00:00
-- url     : https://prove2.me/submissions/e0a0d291-8c8b-40f0-bae9-6e9c30fa85a3

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution :
    checkDualOrthogonal 2 G_hamming74 G_simplex73 = true ∧
    weightEnumFromGen 2 7 G_hamming74 = [1, 0, 0, 7, 7, 0, 0, 1] ∧
    weightEnumFromGen 2 7 G_simplex73 = [1, 0, 0, 0, 7, 0, 0, 0] ∧
    checkMacWilliams 7 4 2 [1, 0, 0, 7, 7, 0, 0, 1] [1, 0, 0, 0, 7, 0, 0, 0] = true ∧
    checkPlessMoments 7 4 2 [1, 0, 0, 7, 7, 0, 0, 1] [1, 0, 0, 0, 7, 0, 0, 0] = true ∧
    checkChi2Parseval 7 4 2 [1, 0, 0, 7, 7, 0, 0, 1] [1, 0, 0, 0, 7, 0, 0, 0] = true := by
  decide
