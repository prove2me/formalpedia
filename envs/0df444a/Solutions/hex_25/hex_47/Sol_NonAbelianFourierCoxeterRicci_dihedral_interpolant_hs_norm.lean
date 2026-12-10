-- Prove2me | solution 1 for NonAbelianFourierCoxeterRicci.dihedral_interpolant_hs_norm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:55:57.352682+00:00
-- url     : https://prove2.me/submissions/ed72f96c-cbc6-451d-b78f-cb21a5de68c6

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci

theorem solution (m k : Int) :
    m * m + 2 * (k - 1) * (m - k) * (m - k) + 2 * (m - k) * (k - 1) * (k - 1) +
      2 * (k - 1) * (m - k) =
    m * (m + 2 * (k - 1) * (m - k)) := by
  grind
