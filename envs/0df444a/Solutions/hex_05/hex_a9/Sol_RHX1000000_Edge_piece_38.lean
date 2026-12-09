-- Prove2me | solution 1 for RHX1000000.Edge.piece_38
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T04:46:44.746564+00:00
-- url     : https://prove2.me/submissions/a84abc6b-aa56-4f9e-8256-167edbe8ee0a

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_a3.hex_2a.Thm_RHX1000000_Run_E38_blk0
import Theorems.hex_41.hex_af.Thm_RHX1000000_Run_E38_blk1
import Theorems.hex_8f.hex_3d.Thm_RHX1000000_Run_E38_blk2
import Theorems.hex_b1.hex_32.Thm_RHX1000000_Run_E38_blk3
import Theorems.hex_38.hex_14.Thm_RHX1000000_Run_E38_blk4
import Theorems.hex_9c.hex_bb.Thm_RHX1000000_Run_E38_blk5
import Theorems.hex_98.hex_7b.Thm_RHX1000000_Run_E38_blk6
import Theorems.hex_a4.hex_4c.Thm_RHX1000000_Run_E38_blk7
import Theorems.hex_61.hex_a1.Thm_RHX1000000_Run_E38_blk8
import Theorems.hex_25.hex_49.Thm_RHX1000000_Run_E38_blk9
import Theorems.hex_df.hex_5c.Thm_RHX1000000_Run_E38_run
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

namespace RHX1000000.Edge.P38
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 38) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E38.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 38) (RHX1000000.Edge.E.pc 38) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (38 + 1)) (RHX1000000.Edge.E.pc 38) = true := by decide +kernel
end RHX1000000.Edge.P38

theorem RHX1000000.Edge.piece_38 : H11K.pieceJ RHX1000000.Edge.E 38 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P38.ok RHX1000000.Edge.P38.i1 RHX1000000.Edge.P38.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 38 = true := by
  apply RHX1000000.Edge.piece_38 <;> assumption
