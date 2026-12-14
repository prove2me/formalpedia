-- Prove2me | solution 2 for BS2_b3ba934b_RI_Batch_9a07c7fecb86
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:20:29.246591+00:00
-- url     : https://prove2.me/submissions/bae12a1c-fbb3-40e4-b8ff-5bf7fb700cfc

import Definitions.hex_0a.hex_b0.Def_BS2_b3ba934b_Endpoint40RecordTreeData
import Definitions.hex_3c.hex_71.Def_BS2_b3ba934b_RecordChunking
set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
open ThreeBoundEndpoint40Records ThreeBoundRecordLookup
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : (ThreeBoundRecordLookup.checkLength ThreeBoundEndpoint40Records.tree 0=true) ∧ (ThreeBoundRecordLookup.checkLength ThreeBoundEndpoint40Records.tree 1=true) ∧ (ThreeBoundRecordLookup.checkLength ThreeBoundEndpoint40Records.tree 2=true) ∧ (ThreeBoundRecordLookup.checkLength ThreeBoundEndpoint40Records.tree 3=true) ∧ True := by
  first | rfl | decide
