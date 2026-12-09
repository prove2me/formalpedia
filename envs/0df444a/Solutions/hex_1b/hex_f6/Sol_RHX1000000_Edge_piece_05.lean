-- Prove2me | solution 1 for RHX1000000.Edge.piece_05
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T01:32:39.232015+00:00
-- url     : https://prove2.me/submissions/502f981d-acb4-40cf-b84a-d964ecb98139

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_4b.hex_29.Thm_RHX1000000_Run_E05_blk0
import Theorems.hex_a2.hex_6c.Thm_RHX1000000_Run_E05_blk1
import Theorems.hex_d9.hex_3d.Thm_RHX1000000_Run_E05_blk2
import Theorems.hex_74.hex_83.Thm_RHX1000000_Run_E05_blk3
import Theorems.hex_fd.hex_b9.Thm_RHX1000000_Run_E05_blk4
import Theorems.hex_f3.hex_5a.Thm_RHX1000000_Run_E05_blk5
import Theorems.hex_b8.hex_48.Thm_RHX1000000_Run_E05_blk6
import Theorems.hex_e8.hex_f5.Thm_RHX1000000_Run_E05_blk7
import Theorems.hex_60.hex_5b.Thm_RHX1000000_Run_E05_blk8
import Theorems.hex_4b.hex_e1.Thm_RHX1000000_Run_E05_blk9
import Theorems.hex_47.hex_7a.Thm_RHX1000000_Run_E05_run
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

namespace RHX1000000.Edge.P05
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 5) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E05.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 5) (RHX1000000.Edge.E.pc 5) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (5 + 1)) (RHX1000000.Edge.E.pc 5) = true := by decide +kernel
end RHX1000000.Edge.P05

theorem RHX1000000.Edge.piece_05 : H11K.pieceJ RHX1000000.Edge.E 5 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P05.ok RHX1000000.Edge.P05.i1 RHX1000000.Edge.P05.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 5 = true := by
  apply RHX1000000.Edge.piece_05 <;> assumption
