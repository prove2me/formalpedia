-- Prove2me | solution 1 for YangMillsClassGapCore.sumS3_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:37:26.694121+00:00
-- url     : https://prove2.me/submissions/c30d33af-87b5-4160-ae0a-2fb302a999ff

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem solution (f g : S3 → Int) :
    sumS3 (fun u => f u + g u) = sumS3 f + sumS3 g := by
  unfold sumS3
  dsimp only
  omega
