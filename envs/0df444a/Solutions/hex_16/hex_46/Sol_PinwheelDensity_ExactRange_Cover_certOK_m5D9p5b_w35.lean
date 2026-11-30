-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w35
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:37:35.575769+00:00
-- url     : https://prove2.me/submissions/fa511814-2a7e-4cda-918c-43b967805a06

import Definitions.hex_92.hex_a2.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w35

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW35 = true := by decide +kernel
