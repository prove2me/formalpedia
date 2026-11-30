-- Prove2me | Definitions.hex_9b.hex_60.Def_BS2_b3ba934b_Endpoint40RecordAssemble09_Composition01_Decl004
-- name    : BS2_b3ba934b_Endpoint40RecordAssemble09_Composition01_Decl004
-- status  : Definition
-- author  : @yousofy
-- created : 2026-10-27T15:58:53.813804+00:00
-- url     : https://prove2.me/theorems/9b60903d-8ea5-44fa-9455-97a8eb26ec6f
-- title:
--   Sensitivity record composition: checked_type6_27_assembly_from4160
-- statement:
--   The unchanged checked theorem ThreeBoundEndpoint40Records.checked_type6_27_assembly_from4160, isolated as one complete proof with its original statement and proof bytes.
-- source:
--   Attached verified checkpoint block_sensitivity_three_bounds; lean_project/Endpoint40RecordAssemble09.lean; original SHA-256 53823f851a266487908c8736d711f23ee98517f598c93fb29c94568a87f671a0; campaign https://prove2.me/campaigns/block-sensitivity-vs-sensitivity

import Definitions.hex_97.hex_19.Def_BS2_b3ba934b_Endpoint40RecordAssemble09_Composition01_Decl003
import Definitions.hex_73.hex_83.Def_BS2_b3ba934b_Endpoint40RecordChecks058_Check05
import Definitions.hex_07.hex_c6.Def_BS2_b3ba934b_Endpoint40RecordChecks058_Check06
import Definitions.hex_b6.hex_3f.Def_BS2_b3ba934b_Endpoint40RecordChecks058_Check07
import Definitions.hex_81.hex_33.Def_BS2_b3ba934b_Endpoint40RecordChecks058_Check08
import Definitions.hex_0a.hex_b0.Def_BS2_b3ba934b_Endpoint40RecordTreeData
import Definitions.hex_3c.hex_71.Def_BS2_b3ba934b_RecordChunking
set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
set_option Elab.async false
namespace ThreeBoundEndpoint40Records
open ThreeBoundRecordLookup

theorem checked_type6_27_assembly_from4160 : checkCasesFrom tree [5,5,5,5,5,5] 4160=true :=
  checkCasesFrom_step tree [5,5,5,5,5,5] 4160 64 checked_type6_27_chunk4160 (checkCasesFrom_step tree [5,5,5,5,5,5] 4224 64 checked_type6_27_chunk4224 (checkCasesFrom_step tree [5,5,5,5,5,5] 4288 64 checked_type6_27_chunk4288 (checkCasesFrom_step tree [5,5,5,5,5,5] 4352 64 checked_type6_27_chunk4352 (checked_type6_27_assembly_from4416))))


end ThreeBoundEndpoint40Records


