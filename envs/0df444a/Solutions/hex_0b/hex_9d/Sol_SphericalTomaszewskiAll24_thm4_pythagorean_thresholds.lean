-- Prove2me | solution 1 for SphericalTomaszewskiAll24.thm4_pythagorean_thresholds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:51:03.869214+00:00
-- url     : https://prove2.me/submissions/4dd3a270-a3ec-4c28-8c89-6cd363a35fcb

import Mathlib
import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24

theorem solution :
    (160 * 160 + 231 * 231 = 281 * 281) ∧
    (104 * 104 + 153 * 153 = 185 * 185) ∧
    (281 - 160 = 11 * 11 ∧ 281 + 160 = 21 * 21 ∧ 231 = 11 * 21) ∧
    (185 - 104 = 9 * 9 ∧ 185 + 104 = 17 * 17 ∧ 153 = 9 * 17) := by norm_num
