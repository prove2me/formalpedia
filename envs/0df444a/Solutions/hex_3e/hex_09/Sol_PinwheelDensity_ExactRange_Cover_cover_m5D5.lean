-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.cover_m5D5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:37:26.705198+00:00
-- url     : https://prove2.me/submissions/5f63bca5-03e7-4c27-af54-63f2e827a1e9

import Definitions.hex_cb.hex_33.Def_PinwheelDensity_ExactRange_Cert_m5D5
import Theorems.hex_c2.hex_fa.Thm_PinwheelDensity_ExactRange_Cover_chunk_sound

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem certOK_m5D5 : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D5 = true := by decide +kernel

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution : Covered RatSchedulable ⟨5, 13, 15, false⟩ (fullR 5 1 5) :=
  chunk_sound _ certM5D5 certOK_m5D5 [] (by simp)
    (.box 0)
    _ (by decide +kernel)
