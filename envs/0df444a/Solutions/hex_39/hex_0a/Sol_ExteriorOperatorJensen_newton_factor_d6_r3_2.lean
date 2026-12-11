-- Prove2me | solution 2 for ExteriorOperatorJensen.newton_factor_d6_r3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:14:02.065611+00:00
-- url     : https://prove2.me/submissions/f82fd1e3-4917-49c7-aa99-75a3f281c083

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution :
    3 * (6 - 3) - (3 - 1) * (6 - 3 - 1) = 5 ∧ 3 * (6 - 3) = 9 := by
  decide
