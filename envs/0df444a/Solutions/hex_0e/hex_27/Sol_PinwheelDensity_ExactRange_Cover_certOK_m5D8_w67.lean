-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w67
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:42:06.25837+00:00
-- url     : https://prove2.me/submissions/68ab0550-4421-4bb4-bdcf-993726f4b818

import Definitions.hex_92.hex_98.Def_PinwheelDensity_ExactRange_Cert_m5D8_w67

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W67 = true := by decide +kernel
