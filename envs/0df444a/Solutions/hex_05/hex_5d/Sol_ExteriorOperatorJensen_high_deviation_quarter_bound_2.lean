-- Prove2me | solution 2 for ExteriorOperatorJensen.high_deviation_quarter_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:13:22.751199+00:00
-- url     : https://prove2.me/submissions/872d47a2-b5b0-4078-b439-5dfd4cc88db1

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution (F L : Int) (h : 2 * L ≤ F) :
    F ≤ 2 * F - 2 * L := by
  omega
