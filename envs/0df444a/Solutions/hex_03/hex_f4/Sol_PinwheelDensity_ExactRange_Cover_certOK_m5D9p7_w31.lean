-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w31
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:46.515334+00:00
-- url     : https://prove2.me/submissions/16273800-0bf9-4c87-8bcf-f629f1d25ad4

import Definitions.hex_1a.hex_bc.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w31

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W31 = true := by decide +kernel
