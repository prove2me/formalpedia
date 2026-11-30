-- Prove2me | Definitions.hex_85.hex_7c.Def_BS2_b3ba934b_Endpoint40RecordAssemble09_Composition02_Decl001
-- name    : BS2_b3ba934b_Endpoint40RecordAssemble09_Composition02_Decl001
-- status  : Definition
-- author  : @yousofy
-- created : 2026-10-27T16:06:59.945653+00:00
-- url     : https://prove2.me/theorems/857c21f0-ef7d-4bef-8b1f-d9b3baa77a75
-- title:
--   Sensitivity record composition: checked_type6_28_assembly_from192
-- statement:
--   The unchanged checked theorem ThreeBoundEndpoint40Records.checked_type6_28_assembly_from192, isolated as one complete proof with its original statement and proof bytes.
-- source:
--   Attached verified checkpoint block_sensitivity_three_bounds; lean_project/Endpoint40RecordAssemble09.lean; original SHA-256 53823f851a266487908c8736d711f23ee98517f598c93fb29c94568a87f671a0; campaign https://prove2.me/campaigns/block-sensitivity-vs-sensitivity

import Definitions.hex_f4.hex_8d.Def_BS2_b3ba934b_Endpoint40RecordAssemble09_Composition02_Decl000
import Definitions.hex_b1.hex_f8.Def_BS2_b3ba934b_Endpoint40RecordChecks060
import Definitions.hex_0a.hex_b0.Def_BS2_b3ba934b_Endpoint40RecordTreeData
import Definitions.hex_3c.hex_71.Def_BS2_b3ba934b_RecordChunking
set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
namespace ThreeBoundEndpoint40Records
open ThreeBoundRecordLookup

theorem checked_type6_28_assembly_from192 : checkCasesFrom tree [5,5,5,5,5,6] 192=true :=
  checkCasesFrom_step tree [5,5,5,5,5,6] 192 64 checked_type6_28_chunk192 (checkCasesFrom_step tree [5,5,5,5,5,6] 256 64 checked_type6_28_chunk256 (checkCasesFrom_step tree [5,5,5,5,5,6] 320 64 checked_type6_28_chunk320 (checkCasesFrom_step tree [5,5,5,5,5,6] 384 40 checked_type6_28_chunk384 (checked_type6_28_assembly_end))))


end ThreeBoundEndpoint40Records


