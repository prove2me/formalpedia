-- Prove2me | solution 1 for DegenerateFlexibleColoring.T20_exact_discrete_gains_d21_to_d25
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:50:58.869539+00:00
-- url     : https://prove2.me/submissions/c452b6bc-0070-4575-a196-87373666b920

import Definitions.hex_27.hex_d0.Def_DegenerateFlexibleColoringCert_90NT7R

open DegenerateFlexibleColoring

theorem solution :
    sharpMinCutAllS 21 36 9 = true ∧
    sharpMinCutAllS 22 38 7 = true ∧
    sharpMinCutAllS 24 41 9 = true ∧
    sharpMinCutAllS 25 43 8 = true := by
  decide
