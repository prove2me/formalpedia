-- Prove2me | solution 1 for GaussianEllipticWickTuran.wick_real_p2_closed_form_k2_k3_k4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:02:46.714671+00:00
-- url     : https://prove2.me/submissions/c2307f8f-1000-48ec-a986-83219b5cbcc9

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem solution :
    -- Using 56 + 8*sqrt(3) > 698564 / 10000:
    38 * 10000 * 10000 < 5440 * 698564 ∧
    41 * 10000 * 10000 < 5870 * 698564 ∧
    44 * 10000 * 10000 < 6299 * 698564 ∧
    5870 * 5 < 3 * 10000 ∧
    6299 * 25 < 16 * 10000 := by decide
