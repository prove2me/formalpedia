-- Prove2me | solution 2 for QuditBH.p1_cover_K4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:07:00.294105+00:00
-- url     : https://prove2.me/submissions/d002cfe5-8051-460d-ab01-1f44d0d64e2d

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem solution :
    let gens := [(1, 0), (1, 1), (1, 2), (1, 3), (0, 1), (2, 1)]
    gens.length = 6 ∧ coversAll 4 gens = true := by
  decide
