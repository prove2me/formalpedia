-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w39
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:27:25.885135+00:00
-- url     : https://prove2.me/submissions/40caa910-ece8-4e60-a910-2a7656b1e5bb

import Definitions.hex_31.hex_45.Def_PinwheelDensity_ExactRange_Cert_m4D9_w39

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W39 = true := by decide +kernel
