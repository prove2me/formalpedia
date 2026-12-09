-- Prove2me | solution 1 for RHX1000000.Edge.piece_08
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T01:58:42.924613+00:00
-- url     : https://prove2.me/submissions/2f9cbd14-16c0-481d-82b0-ffd8b34f03ad

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_7c.hex_8c.Thm_RHX1000000_Run_E08_blk0
import Theorems.hex_3e.hex_cb.Thm_RHX1000000_Run_E08_blk1
import Theorems.hex_e2.hex_c0.Thm_RHX1000000_Run_E08_blk2
import Theorems.hex_0c.hex_ca.Thm_RHX1000000_Run_E08_blk3
import Theorems.hex_2d.hex_cc.Thm_RHX1000000_Run_E08_blk4
import Theorems.hex_97.hex_50.Thm_RHX1000000_Run_E08_blk5
import Theorems.hex_5d.hex_5b.Thm_RHX1000000_Run_E08_blk6
import Theorems.hex_5e.hex_38.Thm_RHX1000000_Run_E08_blk7
import Theorems.hex_8a.hex_db.Thm_RHX1000000_Run_E08_blk8
import Theorems.hex_3e.hex_85.Thm_RHX1000000_Run_E08_blk9
import Theorems.hex_8b.hex_07.Thm_RHX1000000_Run_E08_run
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

namespace RHX1000000.Edge.P08
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 8) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E08.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 8) (RHX1000000.Edge.E.pc 8) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (8 + 1)) (RHX1000000.Edge.E.pc 8) = true := by decide +kernel
end RHX1000000.Edge.P08

theorem RHX1000000.Edge.piece_08 : H11K.pieceJ RHX1000000.Edge.E 8 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P08.ok RHX1000000.Edge.P08.i1 RHX1000000.Edge.P08.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 8 = true := by
  apply RHX1000000.Edge.piece_08 <;> assumption
