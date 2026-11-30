-- Prove2me | solution 1 for BS2_b3ba934b_RI_Batch_747a268f3ca9
-- status  : ACCEPTED   (prove)
-- author  : @yousofy
-- created : 2026-10-27T19:28:30.422867+00:00
-- url     : https://prove2.me/submissions/df8a953c-0c12-463c-83e6-a6cbaadfcb32

import Definitions.hex_0a.hex_b0.Def_BS2_b3ba934b_Endpoint40RecordTreeData
import Definitions.hex_3c.hex_71.Def_BS2_b3ba934b_RecordChunking
import Definitions.hex_57.hex_fd.Def_BS2_b3ba934b_Endpoint40RecordChecks030
set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
open ThreeBoundEndpoint40Records ThreeBoundRecordLookup
attribute [local irreducible] ThreeBoundRecordLookup.checkCasesFrom ThreeBoundRecordLookup.checkCasesChunk ThreeBoundRecordLookup.checkTypes ThreeBoundRecordLookup.checkLength ThreeBoundEndpoint40Records.tree

theorem solution : (ThreeBoundRecordLookup.checkTypes ThreeBoundEndpoint40Records.tree [3,5,5,5,6]=true) ∧ (ThreeBoundRecordLookup.checkTypes ThreeBoundEndpoint40Records.tree [3,5,5,6,7]=true) ∧ (ThreeBoundRecordLookup.checkTypes ThreeBoundEndpoint40Records.tree [3,5,5,7,7]=true) ∧ (ThreeBoundRecordLookup.checkTypes ThreeBoundEndpoint40Records.tree [3,5,7,7,7]=true) ∧ (ThreeBoundRecordLookup.checkTypes ThreeBoundEndpoint40Records.tree [4,4,4,4,4]=true) ∧ (ThreeBoundRecordLookup.checkTypes ThreeBoundEndpoint40Records.tree [4,4,4,4,7]=true) ∧ True := by
  exact ⟨ThreeBoundEndpoint40Records.checked_type5_114, ThreeBoundEndpoint40Records.checked_type5_116, ThreeBoundEndpoint40Records.checked_type5_117, ThreeBoundEndpoint40Records.checked_type5_118, ThreeBoundEndpoint40Records.checked_type5_119, ThreeBoundEndpoint40Records.checked_type5_121, True.intro⟩
