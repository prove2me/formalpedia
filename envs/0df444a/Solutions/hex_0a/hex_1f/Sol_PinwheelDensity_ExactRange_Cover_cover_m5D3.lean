-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.cover_m5D3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:35:10.429844+00:00
-- url     : https://prove2.me/submissions/4fd9fc81-1512-45b9-ad95-ad83899ebfe7

import Definitions.hex_32.hex_a0.Def_PinwheelDensity_ExactRange_Cert_m5D3
import Theorems.hex_c2.hex_fa.Thm_PinwheelDensity_ExactRange_Cover_chunk_sound

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem certOK_m5D3 : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D3 = true := by decide +kernel

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution : Covered RatSchedulable ⟨3, 13, 15, false⟩ (fullR 3 1 5) :=
  chunk_sound _ certM5D3 certOK_m5D3 [] (by simp)
    (.box 0)
    _ (by decide +kernel)
