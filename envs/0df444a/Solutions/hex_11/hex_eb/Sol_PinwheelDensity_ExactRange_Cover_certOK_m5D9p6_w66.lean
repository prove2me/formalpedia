-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w66
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:14:33.873157+00:00
-- url     : https://prove2.me/submissions/5f116b93-e7f7-470a-afd8-96a961be1ae9

import Definitions.hex_0d.hex_cb.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w66

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W66 = true := by decide +kernel
