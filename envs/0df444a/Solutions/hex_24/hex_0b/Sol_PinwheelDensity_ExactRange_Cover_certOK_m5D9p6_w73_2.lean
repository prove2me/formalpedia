-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w73
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:13.317737+00:00
-- url     : https://prove2.me/submissions/bc1cac20-b84c-4dae-ae81-e4e8a0e02474

import Definitions.hex_db.hex_0b.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w73

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W73 = true := by decide +kernel
