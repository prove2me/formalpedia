-- Prove2me | solution 2 for SphericalTomaszewskiAll24.thm4_pythagorean_thresholds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:38:37.819965+00:00
-- url     : https://prove2.me/submissions/61caf554-d6e1-44a8-8ea8-8bec0126fe5c

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24

theorem solution :
    (160 * 160 + 231 * 231 = 281 * 281) ∧
    (104 * 104 + 153 * 153 = 185 * 185) ∧
    (281 - 160 = 11 * 11 ∧ 281 + 160 = 21 * 21 ∧ 231 = 11 * 21) ∧
    (185 - 104 = 9 * 9 ∧ 185 + 104 = 17 * 17 ∧ 153 = 9 * 17) := by
  decide
