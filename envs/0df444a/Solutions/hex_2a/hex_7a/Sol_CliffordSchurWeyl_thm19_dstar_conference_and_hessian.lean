-- Prove2me | solution 1 for CliffordSchurWeyl.thm19_dstar_conference_and_hessian
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:32:06.420236+00:00
-- url     : https://prove2.me/submissions/101c217c-5493-498d-94f5-0eff7e8ad793

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem solution :
    ((-3) * (-3) + 4 * 4 = 5 * 5) ∧
    (30 * 1 = 6 * 5) ∧
    (4 * 6 - 9 * 5 = -21) ∧
    (-21 * 25 = -7 * 75) ∧
    (243 * 4 < 27 * 40) ∧
    (5 * 4 + 10 * 40 = 420) ∧
    (26 * 225 = 5 * 1125 + 225) := by
  decide
