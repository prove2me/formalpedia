-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w29
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:13:45.422516+00:00
-- url     : https://prove2.me/submissions/e3ed270f-02f0-499f-a383-3dd8dfcbbcca

import Definitions.hex_e2.hex_04.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w29

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W29 = true := by decide +kernel
