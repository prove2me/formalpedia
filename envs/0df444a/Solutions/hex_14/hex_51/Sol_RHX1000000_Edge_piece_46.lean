-- Prove2me | solution 1 for RHX1000000.Edge.piece_46
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T05:40:10.955853+00:00
-- url     : https://prove2.me/submissions/def83564-7313-422a-8b02-09f677649f60

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_81.hex_5a.Thm_RHX1000000_Run_E46_blk0
import Theorems.hex_8f.hex_e6.Thm_RHX1000000_Run_E46_blk1
import Theorems.hex_2a.hex_e1.Thm_RHX1000000_Run_E46_blk2
import Theorems.hex_d7.hex_8d.Thm_RHX1000000_Run_E46_blk3
import Theorems.hex_4c.hex_e0.Thm_RHX1000000_Run_E46_blk4
import Theorems.hex_37.hex_00.Thm_RHX1000000_Run_E46_blk5
import Theorems.hex_3e.hex_63.Thm_RHX1000000_Run_E46_blk6
import Theorems.hex_b4.hex_e2.Thm_RHX1000000_Run_E46_blk7
import Theorems.hex_bd.hex_e7.Thm_RHX1000000_Run_E46_blk8
import Theorems.hex_72.hex_91.Thm_RHX1000000_Run_E46_blk9
import Theorems.hex_87.hex_5f.Thm_RHX1000000_Run_E46_run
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

namespace RHX1000000.Edge.P46
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 46) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E46.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 46) (RHX1000000.Edge.E.pc 46) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (46 + 1)) (RHX1000000.Edge.E.pc 46) = true := by decide +kernel
end RHX1000000.Edge.P46

theorem RHX1000000.Edge.piece_46 : H11K.pieceJ RHX1000000.Edge.E 46 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P46.ok RHX1000000.Edge.P46.i1 RHX1000000.Edge.P46.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 46 = true := by
  apply RHX1000000.Edge.piece_46 <;> assumption
