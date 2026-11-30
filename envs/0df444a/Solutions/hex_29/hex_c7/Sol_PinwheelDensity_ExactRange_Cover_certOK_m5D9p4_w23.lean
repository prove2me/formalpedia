-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w23
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:16:19.736148+00:00
-- url     : https://prove2.me/submissions/75221a04-a540-4cb5-8c47-3ead54d00854

import Definitions.hex_82.hex_e5.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w23

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W23 = true := by decide +kernel
