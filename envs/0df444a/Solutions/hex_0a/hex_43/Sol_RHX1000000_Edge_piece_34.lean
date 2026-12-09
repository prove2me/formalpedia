-- Prove2me | solution 1 for RHX1000000.Edge.piece_34
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T04:18:11.635176+00:00
-- url     : https://prove2.me/submissions/578a16ac-b5f5-4e2b-9be1-65d05c368785

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_07.hex_2a.Thm_RHX1000000_Run_E34_blk0
import Theorems.hex_7e.hex_fe.Thm_RHX1000000_Run_E34_blk1
import Theorems.hex_04.hex_ea.Thm_RHX1000000_Run_E34_blk2
import Theorems.hex_d7.hex_66.Thm_RHX1000000_Run_E34_blk3
import Theorems.hex_f2.hex_af.Thm_RHX1000000_Run_E34_blk4
import Theorems.hex_71.hex_e2.Thm_RHX1000000_Run_E34_blk5
import Theorems.hex_01.hex_04.Thm_RHX1000000_Run_E34_blk6
import Theorems.hex_53.hex_04.Thm_RHX1000000_Run_E34_blk7
import Theorems.hex_3a.hex_8e.Thm_RHX1000000_Run_E34_blk8
import Theorems.hex_12.hex_dc.Thm_RHX1000000_Run_E34_blk9
import Theorems.hex_cd.hex_01.Thm_RHX1000000_Run_E34_run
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

namespace RHX1000000.Edge.P34
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 34) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E34.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 34) (RHX1000000.Edge.E.pc 34) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (34 + 1)) (RHX1000000.Edge.E.pc 34) = true := by decide +kernel
end RHX1000000.Edge.P34

theorem RHX1000000.Edge.piece_34 : H11K.pieceJ RHX1000000.Edge.E 34 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P34.ok RHX1000000.Edge.P34.i1 RHX1000000.Edge.P34.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 34 = true := by
  apply RHX1000000.Edge.piece_34 <;> assumption
