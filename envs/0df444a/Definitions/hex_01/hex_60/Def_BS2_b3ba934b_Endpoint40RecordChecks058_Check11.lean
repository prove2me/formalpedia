-- Prove2me | Definitions.hex_01.hex_60.Def_BS2_b3ba934b_Endpoint40RecordChecks058_Check11
-- name    : BS2_b3ba934b_Endpoint40RecordChecks058_Check11
-- status  : Definition
-- author  : @yousofy
-- created : 2026-10-26T15:24:31.475294+00:00
-- url     : https://prove2.me/theorems/01600fac-d785-4cce-8711-b6a50b0329b9
-- title:
--   Sensitivity separation: Endpoint40RecordChecks058 certificate 12
-- statement:
--   The unchanged exhaustive-certificate assertion ThreeBoundEndpoint40Records.checked_type6_27_chunk4544. Its original statement and complete kernel-decide proof are preserved and published separately to reduce work per compilation job.
-- source:
--   Attached verified checkpoint block_sensitivity_three_bounds; lean_project/Endpoint40RecordChecks058.lean; original SHA-256 499fa18ba4b08603af83a80c8353d827c92c075bdee0e6797648ec85b0d437df; campaign https://prove2.me/campaigns/block-sensitivity-vs-sensitivity

import Definitions.hex_2a.hex_07.Def_BS2_b3ba934b_Endpoint40RecordChecks058_Check10
import Definitions.hex_0a.hex_b0.Def_BS2_b3ba934b_Endpoint40RecordTreeData
import Definitions.hex_3c.hex_71.Def_BS2_b3ba934b_RecordChunking
set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
namespace ThreeBoundEndpoint40Records
open ThreeBoundRecordLookup

theorem checked_type6_27_chunk4544 : checkCasesChunk tree [5,5,5,5,5,5] 4544 64=true := by decide +kernel

end ThreeBoundEndpoint40Records


