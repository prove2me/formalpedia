-- Prove2me | solution 4 for QuditBH.p1_cover_K4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:18:11.224983+00:00
-- url     : https://prove2.me/submissions/7f1d1347-d994-435c-9720-01accfa38e3e

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    let gens := [(1, 0), (1, 1), (1, 2), (1, 3), (0, 1), (2, 1)]
    gens.length = 6 ∧ coversAll 4 gens = true := by
  first | rfl | decide
