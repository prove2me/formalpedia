-- Prove2me | solution 1 for BS2_b3ba934b_RI_checked_type6_27_chunk4480
-- status  : ACCEPTED   (prove)
-- author  : @yousofy
-- created : 2026-10-27T19:45:53.384629+00:00
-- url     : https://prove2.me/submissions/2725a39e-5dc4-48ba-b441-2f3c49e3bc34

import Definitions.hex_0a.hex_b0.Def_BS2_b3ba934b_Endpoint40RecordTreeData
import Definitions.hex_3c.hex_71.Def_BS2_b3ba934b_RecordChunking
set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
open ThreeBoundEndpoint40Records ThreeBoundRecordLookup

theorem solution : ThreeBoundRecordLookup.checkCasesChunk ThreeBoundEndpoint40Records.tree [5,5,5,5,5,5] 4480 64=true := by decide +kernel
