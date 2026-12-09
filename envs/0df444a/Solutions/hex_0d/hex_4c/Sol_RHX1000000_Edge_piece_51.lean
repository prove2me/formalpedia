-- Prove2me | solution 1 for RHX1000000.Edge.piece_51
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T06:18:34.167801+00:00
-- url     : https://prove2.me/submissions/fd9d7ab9-a83f-420c-9380-5e4f22f262d5

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_0a.hex_cd.Thm_RHX1000000_Run_E51_blk0
import Theorems.hex_0c.hex_cc.Thm_RHX1000000_Run_E51_blk1
import Theorems.hex_ae.hex_da.Thm_RHX1000000_Run_E51_blk2
import Theorems.hex_81.hex_91.Thm_RHX1000000_Run_E51_blk3
import Theorems.hex_60.hex_5e.Thm_RHX1000000_Run_E51_blk4
import Theorems.hex_a3.hex_42.Thm_RHX1000000_Run_E51_blk5
import Theorems.hex_bf.hex_36.Thm_RHX1000000_Run_E51_blk6
import Theorems.hex_e1.hex_75.Thm_RHX1000000_Run_E51_blk7
import Theorems.hex_de.hex_81.Thm_RHX1000000_Run_E51_blk8
import Theorems.hex_6b.hex_75.Thm_RHX1000000_Run_E51_blk9
import Theorems.hex_f5.hex_79.Thm_RHX1000000_Run_E51_run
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

namespace RHX1000000.Edge.P51
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 51) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E51.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 51) (RHX1000000.Edge.E.pc 51) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (51 + 1)) (RHX1000000.Edge.E.pc 51) = true := by decide +kernel
end RHX1000000.Edge.P51

theorem RHX1000000.Edge.piece_51 : H11K.pieceJ RHX1000000.Edge.E 51 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P51.ok RHX1000000.Edge.P51.i1 RHX1000000.Edge.P51.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 51 = true := by
  apply RHX1000000.Edge.piece_51 <;> assumption
