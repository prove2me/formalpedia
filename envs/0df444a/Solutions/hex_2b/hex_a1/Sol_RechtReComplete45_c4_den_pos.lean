-- Prove2me | solution 1 for RechtReComplete45.c4_den_pos
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:59:54.16723+00:00
-- url     : https://prove2.me/submissions/6c3ec0b2-ceca-49a8-a533-3aecb470c41a

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45
theorem solution (n : Int) (hn : n ≥ 4) : c4Den n > 0 := by
  unfold c4Den
  have h1 : 0 < n - 1 := by omega
  have h2 : 0 < n - 2 := by omega
  repeat apply Int.mul_pos
  all_goals omega
