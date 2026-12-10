-- Prove2me | solution 1 for NonAbelianFourierCoxeterRicci.fourier_dirichlet_cocycle_polarization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:55:11.140905+00:00
-- url     : https://prove2.me/submissions/69a87a6e-783a-4693-84d4-113f058522f9

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci

theorem solution (bg bh : Int) :
    bg * bg + bh * bh - (bh - bg) * (bh - bg) = 2 * (bg * bh) := by
  grind
