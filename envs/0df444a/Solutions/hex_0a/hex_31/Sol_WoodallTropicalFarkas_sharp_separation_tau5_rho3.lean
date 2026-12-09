-- Prove2me | solution 1 for WoodallTropicalFarkas.sharp_separation_tau5_rho3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:55:30.437567+00:00
-- url     : https://prove2.me/submissions/ace8873e-ccfa-4784-adf9-a8e47dd913c3

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem solution :
    let phi : Int :=
      4
      + (0 * 6 + 1 * 5 + 2 * 5 + 3 * 5 + 4 * 5)
      - (0 * 5 + 1 * 5 + 2 * 4 + 3 * 4 + 4 * 5)
      - (0 + 3 + 3 + 3 + 1)
    phi = -1 := by
  decide
