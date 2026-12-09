-- Prove2me | solution 1 for RHX1000000.Edge.piece_50
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T06:02:17.75881+00:00
-- url     : https://prove2.me/submissions/7ded5ce2-928b-4992-b2a0-fb99c9671454

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_1b.hex_45.Thm_RHX1000000_Run_E50_blk0
import Theorems.hex_9b.hex_5d.Thm_RHX1000000_Run_E50_blk1
import Theorems.hex_6e.hex_37.Thm_RHX1000000_Run_E50_blk2
import Theorems.hex_fe.hex_ab.Thm_RHX1000000_Run_E50_blk3
import Theorems.hex_b4.hex_a1.Thm_RHX1000000_Run_E50_blk4
import Theorems.hex_b9.hex_10.Thm_RHX1000000_Run_E50_blk5
import Theorems.hex_99.hex_9d.Thm_RHX1000000_Run_E50_blk6
import Theorems.hex_a4.hex_ad.Thm_RHX1000000_Run_E50_blk7
import Theorems.hex_6e.hex_28.Thm_RHX1000000_Run_E50_blk8
import Theorems.hex_9c.hex_55.Thm_RHX1000000_Run_E50_blk9
import Theorems.hex_ce.hex_8d.Thm_RHX1000000_Run_E50_run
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

namespace RHX1000000.Edge.P50
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 50) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E50.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 50) (RHX1000000.Edge.E.pc 50) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (50 + 1)) (RHX1000000.Edge.E.pc 50) = true := by decide +kernel
end RHX1000000.Edge.P50

theorem RHX1000000.Edge.piece_50 : H11K.pieceJ RHX1000000.Edge.E 50 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P50.ok RHX1000000.Edge.P50.i1 RHX1000000.Edge.P50.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 50 = true := by
  apply RHX1000000.Edge.piece_50 <;> assumption
