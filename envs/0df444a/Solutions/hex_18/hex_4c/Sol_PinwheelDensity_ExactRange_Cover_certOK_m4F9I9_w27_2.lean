-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w27
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:13:45.067045+00:00
-- url     : https://prove2.me/submissions/45c09070-ea42-4c8f-a72f-bc7b0dc2e53a

import Definitions.hex_58.hex_5c.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w27

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W27 = true := by decide +kernel
