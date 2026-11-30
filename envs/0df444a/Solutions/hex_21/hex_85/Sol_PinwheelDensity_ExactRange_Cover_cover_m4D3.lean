-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.cover_m4D3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:30:53.640198+00:00
-- url     : https://prove2.me/submissions/a1b3e0f8-dd7c-4b1e-b6cc-df483f71c2a1

import Definitions.hex_5b.hex_d9.Def_PinwheelDensity_ExactRange_Cert_m4D3
import Theorems.hex_c2.hex_fa.Thm_PinwheelDensity_ExactRange_Cover_chunk_sound

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem certOK_m4D3 : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D3 = true := by decide +kernel

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution : Covered RatSchedulable ⟨3, 17, 20, false⟩ (fullR 3 1 4) :=
  chunk_sound _ certM4D3 certOK_m4D3 [] (by simp)
    (.box 0)
    _ (by decide +kernel)
