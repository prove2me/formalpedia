-- Prove2me | Definitions.hex_f3.hex_bf.Def_BS2_b3ba934b_Endpoint40RecordChecks062_Check05
-- name    : BS2_b3ba934b_Endpoint40RecordChecks062_Check05
-- status  : Definition
-- author  : @yousofy
-- created : 2026-10-26T15:02:23.445265+00:00
-- url     : https://prove2.me/theorems/f3bf4eaf-e8d2-47cf-8446-b3c565d2c1fc
-- title:
--   Sensitivity separation: Endpoint40RecordChecks062 certificate 6
-- statement:
--   The unchanged exhaustive-certificate assertion ThreeBoundEndpoint40Records.checked_type6_29_chunk1600. Its original statement and complete kernel-decide proof are preserved and published separately to reduce work per compilation job.
-- source:
--   Attached verified checkpoint block_sensitivity_three_bounds; lean_project/Endpoint40RecordChecks062.lean; original SHA-256 41d174b0041abc637597ec1868d67eda8a4f986f9f3bfe4311d36bc491e269b4; campaign https://prove2.me/campaigns/block-sensitivity-vs-sensitivity

import Definitions.hex_8e.hex_3a.Def_BS2_b3ba934b_Endpoint40RecordChecks062_Check04
import Definitions.hex_0a.hex_b0.Def_BS2_b3ba934b_Endpoint40RecordTreeData
import Definitions.hex_3c.hex_71.Def_BS2_b3ba934b_RecordChunking
set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
namespace ThreeBoundEndpoint40Records
open ThreeBoundRecordLookup

theorem checked_type6_29_chunk1600 : checkCasesChunk tree [5,5,5,5,5,7] 1600 64=true := by decide +kernel

end ThreeBoundEndpoint40Records


