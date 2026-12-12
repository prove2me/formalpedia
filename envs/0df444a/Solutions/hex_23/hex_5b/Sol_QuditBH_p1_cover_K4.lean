-- Prove2me | solution 1 for QuditBH.p1_cover_K4
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:03:14.700363+00:00
-- url     : https://prove2.me/submissions/6c3a9e47-7597-4d41-adfc-f33de245ddd9

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
theorem solution :
    let gens := [(1, 0), (1, 1), (1, 2), (1, 3), (0, 1), (2, 1)]
    gens.length = 6 ∧ coversAll 4 gens = true := by
  decide +kernel
