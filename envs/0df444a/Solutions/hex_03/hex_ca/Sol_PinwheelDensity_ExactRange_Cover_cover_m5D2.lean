-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.cover_m5D2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:30:43.248959+00:00
-- url     : https://prove2.me/submissions/b1c256e1-8764-48dd-9249-f5c89610909d

import Definitions.hex_20.hex_a4.Def_PinwheelDensity_ExactRange_Cert_m5D2
import Theorems.hex_c2.hex_fa.Thm_PinwheelDensity_ExactRange_Cover_chunk_sound

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem certOK_m5D2 : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D2 = true := by decide +kernel

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution : Covered RatSchedulable ⟨2, 13, 15, false⟩ (fullR 2 1 5) :=
  chunk_sound _ certM5D2 certOK_m5D2 [] (by simp)
    (.box 0)
    _ (by decide +kernel)
