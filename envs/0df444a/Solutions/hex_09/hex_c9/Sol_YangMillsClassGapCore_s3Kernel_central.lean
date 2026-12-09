-- Prove2me | solution 1 for YangMillsClassGapCore.s3Kernel_central
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:37:06.686911+00:00
-- url     : https://prove2.me/submissions/eee9b9b1-92be-4ba5-a36c-d039998e65b5

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S
import Theorems.hex_df.hex_fb.Thm_YangMillsClassGapCore_s3Chi_central

open YangMillsClassGapCore

theorem solution (a : Nat) (u q : S3) :
    s3Kernel a (conj s3Group u q) = s3Kernel a q := by
  unfold s3Kernel
  rw [s3Chi_central, s3Chi_central, s3Chi_central]
