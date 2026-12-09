-- Prove2me | solution 1 for DistanceLaplacianBrouwerCore.cert_diam3_n11
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:04:21.656929+00:00
-- url     : https://prove2.me/submissions/2a4e7e9f-5b4d-4a51-93ec-e4ac4baa8608

import Definitions.hex_5c.hex_c9.Def_DistanceLaplacianBrouwerCore_9JRBJD

open DistanceLaplacianBrouwerCore

theorem solution : checkDiamThreshold 3 11 = true := by decide
