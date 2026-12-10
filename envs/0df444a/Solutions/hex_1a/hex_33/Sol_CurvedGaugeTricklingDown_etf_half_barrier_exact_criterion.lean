-- Prove2me | solution 1 for CurvedGaugeTricklingDown.etf_half_barrier_exact_criterion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:08:26.703251+00:00
-- url     : https://prove2.me/submissions/1b0446e8-074c-4624-80aa-b5bc3a6d2aa1

import Definitions.hex_da.hex_e2.Def_CurvedGaugeTricklingDown_8TSVGE

open CurvedGaugeTricklingDown

theorem solution (n r : Int) :
    4 * (n - 1) * (n - r) - r * (n - 2) * (n - 2)
      = 4 * n * (n - 1) - r * n * n := by
  grind
