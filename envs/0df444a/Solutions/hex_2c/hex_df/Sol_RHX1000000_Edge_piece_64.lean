-- Prove2me | solution 1 for RHX1000000.Edge.piece_64
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T07:35:51.928264+00:00
-- url     : https://prove2.me/submissions/c8b06118-d361-4c3e-8583-a762aa4b3d79

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_a2.hex_9b.Thm_RHX1000000_Run_E64_blk0
import Theorems.hex_9a.hex_12.Thm_RHX1000000_Run_E64_blk1
import Theorems.hex_cf.hex_7b.Thm_RHX1000000_Run_E64_blk2
import Theorems.hex_cc.hex_4e.Thm_RHX1000000_Run_E64_blk3
import Theorems.hex_d9.hex_4f.Thm_RHX1000000_Run_E64_blk4
import Theorems.hex_76.hex_9c.Thm_RHX1000000_Run_E64_blk5
import Theorems.hex_20.hex_4c.Thm_RHX1000000_Run_E64_blk6
import Theorems.hex_fe.hex_7d.Thm_RHX1000000_Run_E64_blk7
import Theorems.hex_05.hex_90.Thm_RHX1000000_Run_E64_blk8
import Theorems.hex_2a.hex_ac.Thm_RHX1000000_Run_E64_blk9
import Theorems.hex_66.hex_5e.Thm_RHX1000000_Run_E64_run
import Theorems.hex_93.hex_54.Thm_RHX_accBeq_eq
import Theorems.hex_05.hex_a8.Thm_RHX_accsBeq_eq
import Theorems.hex_22.hex_be.Thm_RHX_boxOK_of_run
import Theorems.hex_fd.hex_63.Thm_RHX_cellOK_of_run
import Theorems.hex_89.hex_99.Thm_RHX_pieceJ_of
import Theorems.hex_dd.hex_3a.Thm_RHX_pieceOK_of
import Theorems.hex_14.hex_7a.Thm_RHX_pieceOK_of_run
import Theorems.hex_71.hex_2a.Thm_RHX_runO_add
import Theorems.hex_4a.hex_49.Thm_RHX_runO_chain
import Theorems.hex_ae.hex_a7.Thm_RHX_runO_succ
import Theorems.hex_4e.hex_19.Thm_RHX_stoBeq_eq
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open ArbEcon.Off

namespace RHX1000000.Edge.P64
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 64) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E64.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 64) (RHX1000000.Edge.E.pc 64) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (64 + 1)) (RHX1000000.Edge.E.pc 64) = true := by decide +kernel
end RHX1000000.Edge.P64

theorem RHX1000000.Edge.piece_64 : H11K.pieceJ RHX1000000.Edge.E 64 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P64.ok RHX1000000.Edge.P64.i1 RHX1000000.Edge.P64.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 64 = true := by
  apply RHX1000000.Edge.piece_64 <;> assumption
