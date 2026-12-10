-- Prove2me | solution 1 for NonAbelianFourierCoxeterRicci.dihedral_interpolant_orthogonality_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:56:14.203905+00:00
-- url     : https://prove2.me/submissions/0354ce72-13ae-47fc-a908-6e8c230eac41

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci

theorem solution (m k l : Int) :
    2 * (k - 1) * (m - l) - 2 * (k - 1) * (m - l) - 2 * (m - l) * (k - 1) +
      2 * (k - 1) * (m - l) = 0 := by
  grind
