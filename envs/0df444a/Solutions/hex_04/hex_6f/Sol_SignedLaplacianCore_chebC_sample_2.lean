-- Prove2me | solution 2 for SignedLaplacianCore.chebC_sample
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:04:14.955207+00:00
-- url     : https://prove2.me/submissions/d1931855-de59-4e87-b949-d3d63af40482

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem solution : chebC 0 = 1 ∧ chebC 1 = 2 ∧ chebC 2 = 7 ∧ chebC 3 = 26 ∧ chebC 4 = 97 := by
  decide
