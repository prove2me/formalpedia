-- Prove2me | solution 1 for NonAbelianFourierCoxeterRicci.six_chamber_facet_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:56:48.067195+00:00
-- url     : https://prove2.me/submissions/eb7e8eb8-4df4-44f6-9d9f-a74da89cfb19

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci

theorem solution (m k : Int) :
    ((m - k + 1) - (m - k) + k - (k - 1) - 1 - 1 = 0) ∧
    ((m - k + 1) - (m - k) - 1 = 0) ∧
    ((m - k + 1) + k - 1 = m) ∧
    (k - (k - 1) - 1 = 0) := by
  grind
