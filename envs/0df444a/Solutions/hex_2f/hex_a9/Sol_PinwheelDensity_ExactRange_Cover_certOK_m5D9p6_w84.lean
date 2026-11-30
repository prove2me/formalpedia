-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w84
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:00:56.389749+00:00
-- url     : https://prove2.me/submissions/c9e058af-3b2a-4be5-8b9f-cf7075d314e0

import Definitions.hex_9d.hex_df.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w84

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W84 = true := by decide +kernel
