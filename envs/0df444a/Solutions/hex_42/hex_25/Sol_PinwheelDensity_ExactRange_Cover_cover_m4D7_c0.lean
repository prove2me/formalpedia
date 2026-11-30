-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.cover_m4D7_c0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:28:26.271515+00:00
-- url     : https://prove2.me/submissions/1c8b1eb2-3ead-4a9a-aa44-0643cadeeffb

import Definitions.hex_6a.hex_cd.Def_PinwheelDensity_ExactRange_Cert_m4D7_c0
import Definitions.hex_e2.hex_41.Def_PinwheelDensity_ExactRange_CoverCodec
import Theorems.hex_c2.hex_fa.Thm_PinwheelDensity_ExactRange_Cover_chunk_sound

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem certOK_m4D7_c0 : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D7_c0 = true := by decide +kernel

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution :
    Covered RatSchedulable
    ⟨7, 17, 20, false⟩
    [(⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 8, true⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨40, 459, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩)] :=
  chunk_sound _ certM4D7_c0 certOK_m4D7_c0 [] (by simp)
    (sF 0 3 13 (bx 28) (sF 3 4 45 (sF 6 1 15 (bx 30) (sF 2 11 102 (bx 0) (sF 1 1 6 (bx 10) (sF 5 1 14 (bx 11) (sF 1 19 100 (sF 0 6 25 (bx 8) (sT 5 1 13 (bx 9) (sF 2 4 35 (sF 6 3 35 (bx 5) .empty) (sT 1 3 17 (sT 6 2 23 (bx 1) .empty) (sF 6 1 14 (sT 0 1 4 (bx 6) (sT 4 2 23 (bx 13) .empty)) (sF 4 25 288 (bx 4) .empty)))))) (sF 4 13 153 (bx 12) (sT 4 2 23 (bx 13) (sF 2 4 35 (bx 5) (bx 6))))))))) (sT 1 5 24 (sF 6 2 31 (bx 3) (sT 5 1 13 (bx 9) (sF 1 1 6 (bx 10) (sF 6 1 14 (sT 0 1 4 (bx 6) (sF 4 25 288 (bx 4) (sT 3 1 9 (sF 2 4 35 (bx 5) (bx 1)) .empty))) (sF 2 11 102 (bx 0) (sF 0 6 25 (sF 1 19 100 (bx 8) (bx 4)) (sF 2 4 35 (sF 6 3 35 (bx 5) .empty) (sT 1 3 17 (bx 1) (bx 4))))))))) (sF 2 1 10 (bx 0) (sF 6 1 22 (sF 1 5 22 (bx 29) (sT 1 1 4 (bx 29) (sF 5 1 16 (bx 31) (sF 4 1 12 (bx 15) (sF 5 1 14 (bx 11) (bx 0)))))) (sT 5 1 19 (bx 14) (sF 2 11 102 (bx 0) (sT 4 1 14 (bx 7) (sT 3 2 19 (sF 6 1 16 (sT 1 1 4 (bx 29) .empty) (sF 4 13 153 (bx 12) (bx 2))) (sF 4 1 12 (bx 15) (bx 29)))))))))))
    _ (by decide +kernel)
