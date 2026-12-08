-- Prove2me | solution 2 for SignedLaplacianCore.chebB_sample
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:04:31.706688+00:00
-- url     : https://prove2.me/submissions/3b93d2d5-9b23-4408-8b24-296037247b79

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem solution : chebB 0 = 1 ∧ chebB 1 = 3 ∧ chebB 2 = 11 ∧ chebB 3 = 41 ∧ chebB 4 = 153 := by
  decide
