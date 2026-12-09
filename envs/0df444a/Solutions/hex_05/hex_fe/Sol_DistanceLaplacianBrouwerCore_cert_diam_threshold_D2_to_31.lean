-- Prove2me | solution 1 for DistanceLaplacianBrouwerCore.cert_diam_threshold_D2_to_31
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:04:38.362873+00:00
-- url     : https://prove2.me/submissions/e7c00d56-d51b-4bf8-b6c0-d6e4357478f3

import Definitions.hex_5c.hex_c9.Def_DistanceLaplacianBrouwerCore_9JRBJD

open DistanceLaplacianBrouwerCore

theorem solution :
    smallDiamTable.all (fun p =>
      let D := p.1
      let s := p.2
      (3 * s * s ≥ 4 * D * D * D) &&
      (3 * (s - 1) * (s - 1) < 4 * D * D * D) &&
      checkDiamThreshold D (s + 3 * D)) = true := by
  decide
