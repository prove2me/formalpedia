-- Prove2me | Definitions.hex_58.hex_6e.Def_BS2_b3ba934b_Endpoint40RecordAssemble09_Composition01_Decl006
-- name    : BS2_b3ba934b_Endpoint40RecordAssemble09_Composition01_Decl006
-- status  : Definition
-- author  : @yousofy
-- created : 2026-10-27T16:16:08.570745+00:00
-- url     : https://prove2.me/theorems/586eb67d-5776-4b1e-9fbb-1fed77eeb901
-- title:
--   Sensitivity record composition: checked_type6_27_assembly_from3648
-- statement:
--   The unchanged checked theorem ThreeBoundEndpoint40Records.checked_type6_27_assembly_from3648, isolated as one complete proof with its original statement and proof bytes.
-- source:
--   Attached verified checkpoint block_sensitivity_three_bounds; lean_project/Endpoint40RecordAssemble09.lean; original SHA-256 53823f851a266487908c8736d711f23ee98517f598c93fb29c94568a87f671a0; campaign https://prove2.me/campaigns/block-sensitivity-vs-sensitivity

import Definitions.hex_84.hex_54.Def_BS2_b3ba934b_Endpoint40RecordAssemble09_Composition01_Decl005
import Definitions.hex_71.hex_7d.Def_BS2_b3ba934b_Endpoint40RecordChecks057
import Definitions.hex_b6.hex_f0.Def_BS2_b3ba934b_Endpoint40RecordChecks058_Check00
import Definitions.hex_0a.hex_b0.Def_BS2_b3ba934b_Endpoint40RecordTreeData
import Definitions.hex_3c.hex_71.Def_BS2_b3ba934b_RecordChunking
set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
namespace ThreeBoundEndpoint40Records
open ThreeBoundRecordLookup

theorem checked_type6_27_assembly_from3648 : checkCasesFrom tree [5,5,5,5,5,5] 3648=true :=
  checkCasesFrom_step tree [5,5,5,5,5,5] 3648 64 checked_type6_27_chunk3648 (checkCasesFrom_step tree [5,5,5,5,5,5] 3712 64 checked_type6_27_chunk3712 (checkCasesFrom_step tree [5,5,5,5,5,5] 3776 64 checked_type6_27_chunk3776 (checkCasesFrom_step tree [5,5,5,5,5,5] 3840 64 checked_type6_27_chunk3840 (checked_type6_27_assembly_from3904))))


end ThreeBoundEndpoint40Records


