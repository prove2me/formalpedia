-- Prove2me | solution 1 for DistanceLaplacianBrouwerCore.cert_path_and_crossover_constants
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:04:55.13501+00:00
-- url     : https://prove2.me/submissions/8219d36d-de2c-4021-b82a-92ede00794ea

import Definitions.hex_5c.hex_c9.Def_DistanceLaplacianBrouwerCore_9JRBJD

open DistanceLaplacianBrouwerCore

theorem solution :
    (27 * 100000 * 100000 > (500000 + 6 * 3269) * (500000 + 6 * 3269)) ∧
    (27 * 100000 * 100000 < (500000 + 6 * 3270) * (500000 + 6 * 3270)) ∧
    (2 * 100000 * 100000 > 141420 * 141420) ∧
    (2 * 100000 * 100000 < 141422 * 141422) ∧
    (29 * 29 * (4 * 30 * 30 * 30) ≥ 3 * (6 * 30 * 30 + 3 * 30) * (6 * 30 * 30 + 3 * 30)) ∧
    (7 * 31 > 216) := by
  decide
