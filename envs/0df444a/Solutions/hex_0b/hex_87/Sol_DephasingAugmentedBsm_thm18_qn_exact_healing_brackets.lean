-- Prove2me | solution 1 for DephasingAugmentedBsm.thm18_qn_exact_healing_brackets
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:08:48.062998+00:00
-- url     : https://prove2.me/submissions/3712882e-8953-4d57-aebe-b682b18dc4b7

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem solution :
    -- Q_2(1,7) coherence at g = 1/2: (5a - b) + 4*g = 0
    (((5 * 1 - 7 : Int) * 2 + 4 * 1) = 0) ∧
    -- Q_3(1,3): homogenized qnCartanQuad(8, 3, 1, 3, G/10000) * 10000^2
    (((8 + 2 : Int) * 10 * 738 ^ 2 + 2 * 8 * 3 * 1 * 10 * 738 * 10000 - 3 * 1 * 3 * (4 * 3 - 8 * 1) * 10000 ^ 2) < 0) ∧
    ((0 : Int) < (8 + 2) * 10 * 739 ^ 2 + 2 * 8 * 3 * 1 * 10 * 739 * 10000 - 3 * 1 * 3 * (4 * 3 - 8 * 1) * 10000 ^ 2) ∧
    -- Q_4(1,3): homogenized qnCartanQuad(16, 4, 1, 3, G/10000) * 10000^2
    (((16 + 2 : Int) * 10 * 1828 ^ 2 + 2 * 16 * 4 * 1 * 10 * 1828 * 10000 - 4 * 1 * 3 * (12 * 3 - 16 * 1) * 10000 ^ 2) < 0) ∧
    ((0 : Int) < (16 + 2) * 10 * 1829 ^ 2 + 2 * 16 * 4 * 1 * 10 * 1829 * 10000 - 4 * 1 * 3 * (12 * 3 - 16 * 1) * 10000 ^ 2) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩
