-- Prove2me | Definitions.hex_ee.hex_22.Def_BS2_b3ba934b_Endpoint40RecordChecks063_Check06
-- name    : BS2_b3ba934b_Endpoint40RecordChecks063_Check06
-- status  : Definition
-- author  : @yousofy
-- created : 2026-10-26T15:02:11.468131+00:00
-- url     : https://prove2.me/theorems/ee2248ff-54bd-438d-a100-1537e9a17378
-- title:
--   Sensitivity separation: Endpoint40RecordChecks063 certificate 7
-- statement:
--   The unchanged exhaustive-certificate assertion ThreeBoundEndpoint40Records.checked_type6_31_chunk128. Its original statement and complete kernel-decide proof are preserved and published separately to reduce work per compilation job.
-- source:
--   Attached verified checkpoint block_sensitivity_three_bounds; lean_project/Endpoint40RecordChecks063.lean; original SHA-256 be473fbf748907b12f5977b479be61994a26245bca16188173dfe2b2df4c0721; campaign https://prove2.me/campaigns/block-sensitivity-vs-sensitivity

import Definitions.hex_c2.hex_e4.Def_BS2_b3ba934b_Endpoint40RecordChecks063_Check05
import Definitions.hex_0a.hex_b0.Def_BS2_b3ba934b_Endpoint40RecordTreeData
import Definitions.hex_3c.hex_71.Def_BS2_b3ba934b_RecordChunking
set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
namespace ThreeBoundEndpoint40Records
open ThreeBoundRecordLookup

theorem checked_type6_31_chunk128 : checkCasesChunk tree [5,5,5,5,7,7] 128 64=true := by decide +kernel

end ThreeBoundEndpoint40Records


