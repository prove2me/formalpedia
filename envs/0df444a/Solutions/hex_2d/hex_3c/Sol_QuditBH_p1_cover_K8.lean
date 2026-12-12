-- Prove2me | solution 1 for QuditBH.p1_cover_K8
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:03:10.450279+00:00
-- url     : https://prove2.me/submissions/93638063-e4b6-4ef8-8387-fa0473bd1301

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
theorem solution :
    let gens := [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7),
                 (0, 1), (2, 1), (4, 1), (6, 1)]
    gens.length = 12 ∧ coversAll 8 gens = true := by
  decide +kernel
