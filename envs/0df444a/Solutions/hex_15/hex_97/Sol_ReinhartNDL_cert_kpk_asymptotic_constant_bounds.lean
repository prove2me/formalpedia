-- Prove2me | solution 1 for ReinhartNDL.cert_kpk_asymptotic_constant_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:42:38.944065+00:00
-- url     : https://prove2.me/submissions/1cac1b16-e1ce-4991-8fb9-afa1344184f5

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK

open ReinhartNDL

theorem solution :
    (3 * (2309401 * 2309401) < 16 * 1000000000000) ∧
    (16 * 1000000000000 < 3 * (2309402 * 2309402)) := by
  decide
