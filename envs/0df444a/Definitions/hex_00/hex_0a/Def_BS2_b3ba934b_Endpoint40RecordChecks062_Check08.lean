-- Prove2me | Definitions.hex_00.hex_0a.Def_BS2_b3ba934b_Endpoint40RecordChecks062_Check08
-- name    : BS2_b3ba934b_Endpoint40RecordChecks062_Check08
-- status  : Definition
-- author  : @yousofy
-- created : 2026-10-26T15:08:27.234565+00:00
-- url     : https://prove2.me/theorems/000a400c-d8ae-4321-9e2f-0de6b7d69765
-- title:
--   Sensitivity separation: Endpoint40RecordChecks062 certificate 9
-- statement:
--   The unchanged exhaustive-certificate assertion ThreeBoundEndpoint40Records.checked_type6_29_chunk1792. Its original statement and complete kernel-decide proof are preserved and published separately to reduce work per compilation job.
-- source:
--   Attached verified checkpoint block_sensitivity_three_bounds; lean_project/Endpoint40RecordChecks062.lean; original SHA-256 41d174b0041abc637597ec1868d67eda8a4f986f9f3bfe4311d36bc491e269b4; campaign https://prove2.me/campaigns/block-sensitivity-vs-sensitivity

import Definitions.hex_3a.hex_14.Def_BS2_b3ba934b_Endpoint40RecordChecks062_Check07
import Definitions.hex_0a.hex_b0.Def_BS2_b3ba934b_Endpoint40RecordTreeData
import Definitions.hex_3c.hex_71.Def_BS2_b3ba934b_RecordChunking
set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
namespace ThreeBoundEndpoint40Records
open ThreeBoundRecordLookup

theorem checked_type6_29_chunk1792 : checkCasesChunk tree [5,5,5,5,5,7] 1792 64=true := by decide +kernel

end ThreeBoundEndpoint40Records


