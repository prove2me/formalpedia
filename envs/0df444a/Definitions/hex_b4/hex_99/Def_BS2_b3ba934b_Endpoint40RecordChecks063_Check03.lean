-- Prove2me | Definitions.hex_b4.hex_99.Def_BS2_b3ba934b_Endpoint40RecordChecks063_Check03
-- name    : BS2_b3ba934b_Endpoint40RecordChecks063_Check03
-- status  : Definition
-- author  : @yousofy
-- created : 2026-10-26T14:58:38.376115+00:00
-- url     : https://prove2.me/theorems/b4993ad0-e12d-4ea3-9b00-c83370daf439
-- title:
--   Sensitivity separation: Endpoint40RecordChecks063 certificate 4
-- statement:
--   The unchanged exhaustive-certificate assertion ThreeBoundEndpoint40Records.checked_type6_30_chunk64. Its original statement and complete kernel-decide proof are preserved and published separately to reduce work per compilation job.
-- source:
--   Attached verified checkpoint block_sensitivity_three_bounds; lean_project/Endpoint40RecordChecks063.lean; original SHA-256 be473fbf748907b12f5977b479be61994a26245bca16188173dfe2b2df4c0721; campaign https://prove2.me/campaigns/block-sensitivity-vs-sensitivity

import Definitions.hex_b4.hex_2b.Def_BS2_b3ba934b_Endpoint40RecordChecks063_Check02
import Definitions.hex_0a.hex_b0.Def_BS2_b3ba934b_Endpoint40RecordTreeData
import Definitions.hex_3c.hex_71.Def_BS2_b3ba934b_RecordChunking
set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
namespace ThreeBoundEndpoint40Records
open ThreeBoundRecordLookup

theorem checked_type6_30_chunk64 : checkCasesChunk tree [5,5,5,5,6,7] 64 16=true := by decide +kernel

end ThreeBoundEndpoint40Records


