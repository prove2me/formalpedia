-- Prove2me | solution 1 for BesselWronskianParity.small_beta_rho_leading_coeffs
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:04:53.846577+00:00
-- url     : https://prove2.me/submissions/28a1c0e0-ff38-4aa5-95f1-ff9d46f26aad

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem solution :
    (128 * 4 : Int) = 512
    ∧ (256 * 2 : Int) = 512
    ∧ (2 * 2048 : Int) = 8 * 512
    ∧ (2048 * 2 : Int) = 16 * 256 := by
  decide
