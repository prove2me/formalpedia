-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.cover_m4D1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:30:43.118692+00:00
-- url     : https://prove2.me/submissions/1152d9ec-e9b6-4a39-9049-a3cb99724d23

import Definitions.hex_37.hex_45.Def_PinwheelDensity_ExactRange_Cert_m4D1
import Theorems.hex_c2.hex_fa.Thm_PinwheelDensity_ExactRange_Cover_chunk_sound

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem certOK_m4D1 : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D1 = true := by decide +kernel

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution : Covered RatSchedulable ⟨1, 17, 20, false⟩ (fullR 1 1 4) :=
  chunk_sound _ certM4D1 certOK_m4D1 [] (by simp)
    (.box 0)
    _ (by decide +kernel)
