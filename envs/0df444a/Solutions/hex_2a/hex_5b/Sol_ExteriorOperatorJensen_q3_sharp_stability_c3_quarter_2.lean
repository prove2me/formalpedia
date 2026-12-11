-- Prove2me | solution 2 for ExteriorOperatorJensen.q3_sharp_stability_c3_quarter
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:08:19.01581+00:00
-- url     : https://prove2.me/submissions/6e27e044-c422-4c0a-a71a-add2a313644a

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution (tr2 tr3 M : Int)
    (hfloor : 0 ≤ M * tr2 + 2 * tr3) :
    M * tr2 ≤ 3 * (M * tr2) + 4 * tr3 := by
  omega
