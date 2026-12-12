-- Prove2me | solution 2 for QuditBH.p1_cover_K8
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:07:28.567402+00:00
-- url     : https://prove2.me/submissions/cf8d8ffa-2523-408c-a9c6-9f36a08e3279

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem solution :
    let gens := [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7),
                 (0, 1), (2, 1), (4, 1), (6, 1)]
    gens.length = 12 ∧ coversAll 8 gens = true := by
  decide
