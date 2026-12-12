-- Prove2me | solution 1 for MacWilliamsChi2Coding.cert_ext_hamming_8_4_4_self_dual_two_weight
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:42:00.392463+00:00
-- url     : https://prove2.me/submissions/3351a648-5013-40c0-bd5b-3c3fcdd5877d

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution :
    checkDualOrthogonal 2 G_extHamming84 G_extHamming84 = true ∧
    weightEnumFromGen 2 8 G_extHamming84 = [1, 0, 0, 0, 14, 0, 0, 0, 1] ∧
    checkMacWilliams 8 4 2 [1, 0, 0, 0, 14, 0, 0, 0, 1] [1, 0, 0, 0, 14, 0, 0, 0, 1] = true ∧
    checkPlessMoments 8 4 2 [1, 0, 0, 0, 14, 0, 0, 0, 1] [1, 0, 0, 0, 14, 0, 0, 0, 1] = true ∧
    checkChi2Parseval 8 4 2 [1, 0, 0, 0, 14, 0, 0, 0, 1] [1, 0, 0, 0, 14, 0, 0, 0, 1] = true ∧
    bdDefect 4 8 [(4, 14), (8, 1)] = 0 := by
  decide
