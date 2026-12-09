-- Prove2me | solution 1 for WoodallTropicalFarkas.sharp_separation_tau4_rho4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:55:19.033078+00:00
-- url     : https://prove2.me/submissions/998c3c08-c9a1-4462-806b-3967ad58fb82

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem solution :
    let phi : Int :=
      3
      + (0 * 6 + 1 * 4 + 2 * 6 + 3 * 4)
      - (0 * 5 + 1 * 3 + 2 * 5 + 3 * 3)
      - (0 + 3 + (1 + 4) + (0 + 0 + 3))
    phi = -2 := by
  decide
