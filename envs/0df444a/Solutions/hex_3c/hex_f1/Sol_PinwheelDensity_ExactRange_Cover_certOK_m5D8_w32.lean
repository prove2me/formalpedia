-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w32
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:28:41.10399+00:00
-- url     : https://prove2.me/submissions/f0a91306-a8c5-43ad-b861-e8a494699305

import Definitions.hex_e0.hex_de.Def_PinwheelDensity_ExactRange_Cert_m5D8_w32

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W32 = true := by decide +kernel
