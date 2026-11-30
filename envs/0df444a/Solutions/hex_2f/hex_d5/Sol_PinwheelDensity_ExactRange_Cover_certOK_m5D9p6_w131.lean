-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w131
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:12:33.651482+00:00
-- url     : https://prove2.me/submissions/d478a734-5ed0-4bb5-9b5f-76c4da85ff76

import Definitions.hex_31.hex_5c.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w131

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W131 = true := by decide +kernel
