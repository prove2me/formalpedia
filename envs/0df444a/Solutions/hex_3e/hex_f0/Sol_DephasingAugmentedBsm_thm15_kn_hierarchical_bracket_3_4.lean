-- Prove2me | solution 1 for DephasingAugmentedBsm.thm15_kn_hierarchical_bracket_3_4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:07:57.556076+00:00
-- url     : https://prove2.me/submissions/de023b30-bf9e-4424-ab72-4739dd4b0383

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem solution :
    let H (P G D : Int) := G ^ 2 * P * (2 * P + D) + 2 * G * (D - P) * (2 * P + D) * D
                         + (D - P) * (D - 2 * P) * D ^ 2
    H 750 88 1000 < 0 ∧ 0 < H 750 89 1000 := by
  constructor <;> decide
