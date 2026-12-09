-- Prove2me | solution 1 for RHX1000000.Edge.piece_18
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T02:44:13.040613+00:00
-- url     : https://prove2.me/submissions/222d2dd7-6267-44d7-b4b9-8962d820e8fd

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_73.hex_74.Thm_RHX1000000_Run_E18_blk0
import Theorems.hex_13.hex_1a.Thm_RHX1000000_Run_E18_blk1
import Theorems.hex_fc.hex_31.Thm_RHX1000000_Run_E18_blk2
import Theorems.hex_1c.hex_22.Thm_RHX1000000_Run_E18_blk3
import Theorems.hex_41.hex_08.Thm_RHX1000000_Run_E18_blk4
import Theorems.hex_2e.hex_6d.Thm_RHX1000000_Run_E18_blk5
import Theorems.hex_02.hex_03.Thm_RHX1000000_Run_E18_blk6
import Theorems.hex_56.hex_d6.Thm_RHX1000000_Run_E18_blk7
import Theorems.hex_72.hex_6e.Thm_RHX1000000_Run_E18_blk8
import Theorems.hex_66.hex_17.Thm_RHX1000000_Run_E18_blk9
import Theorems.hex_cc.hex_3e.Thm_RHX1000000_Run_E18_run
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

namespace RHX1000000.Edge.P18
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 18) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E18.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 18) (RHX1000000.Edge.E.pc 18) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (18 + 1)) (RHX1000000.Edge.E.pc 18) = true := by decide +kernel
end RHX1000000.Edge.P18

theorem RHX1000000.Edge.piece_18 : H11K.pieceJ RHX1000000.Edge.E 18 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P18.ok RHX1000000.Edge.P18.i1 RHX1000000.Edge.P18.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 18 = true := by
  apply RHX1000000.Edge.piece_18 <;> assumption
