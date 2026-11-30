-- Prove2me | Definitions.hex_b7.hex_6a.Def_BS2_b3ba934b_Endpoint40RecordAssemble09_Composition03_Decl005
-- name    : BS2_b3ba934b_Endpoint40RecordAssemble09_Composition03_Decl005
-- status  : Definition
-- author  : @yousofy
-- created : 2026-10-27T17:41:38.010636+00:00
-- url     : https://prove2.me/theorems/b76a9be2-7019-4f2e-808b-8796d1666fb8
-- title:
--   Sensitivity record composition: checked_type6_29_assembly_from896
-- statement:
--   The unchanged checked theorem ThreeBoundEndpoint40Records.checked_type6_29_assembly_from896, isolated as one complete proof with its original statement and proof bytes.
-- source:
--   Attached verified checkpoint block_sensitivity_three_bounds; lean_project/Endpoint40RecordAssemble09.lean; original SHA-256 53823f851a266487908c8736d711f23ee98517f598c93fb29c94568a87f671a0; campaign https://prove2.me/campaigns/block-sensitivity-vs-sensitivity

import Definitions.hex_d5.hex_e2.Def_BS2_b3ba934b_Endpoint40RecordAssemble09_Composition03_Decl004
import Definitions.hex_6d.hex_32.Def_BS2_b3ba934b_Endpoint40RecordChecks061
import Definitions.hex_0a.hex_b0.Def_BS2_b3ba934b_Endpoint40RecordTreeData
import Definitions.hex_3c.hex_71.Def_BS2_b3ba934b_RecordChunking
set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
namespace ThreeBoundEndpoint40Records
open ThreeBoundRecordLookup

theorem checked_type6_29_assembly_from896 : checkCasesFrom tree [5,5,5,5,5,7] 896=true :=
  checkCasesFrom_step tree [5,5,5,5,5,7] 896 64 checked_type6_29_chunk896 (checkCasesFrom_step tree [5,5,5,5,5,7] 960 64 checked_type6_29_chunk960 (checkCasesFrom_step tree [5,5,5,5,5,7] 1024 64 checked_type6_29_chunk1024 (checkCasesFrom_step tree [5,5,5,5,5,7] 1088 64 checked_type6_29_chunk1088 (checked_type6_29_assembly_from1152))))


end ThreeBoundEndpoint40Records


