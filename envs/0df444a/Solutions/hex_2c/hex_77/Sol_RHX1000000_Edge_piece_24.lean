-- Prove2me | solution 1 for RHX1000000.Edge.piece_24
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T03:23:08.234852+00:00
-- url     : https://prove2.me/submissions/e9b1ff6e-8c66-4e93-87e3-cb338263d3d9

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_79.hex_cb.Thm_RHX1000000_Run_E24_blk0
import Theorems.hex_74.hex_02.Thm_RHX1000000_Run_E24_blk1
import Theorems.hex_1a.hex_7e.Thm_RHX1000000_Run_E24_blk2
import Theorems.hex_27.hex_5b.Thm_RHX1000000_Run_E24_blk3
import Theorems.hex_92.hex_65.Thm_RHX1000000_Run_E24_blk4
import Theorems.hex_b1.hex_f0.Thm_RHX1000000_Run_E24_blk5
import Theorems.hex_4c.hex_1d.Thm_RHX1000000_Run_E24_blk6
import Theorems.hex_68.hex_16.Thm_RHX1000000_Run_E24_blk7
import Theorems.hex_7c.hex_08.Thm_RHX1000000_Run_E24_blk8
import Theorems.hex_b2.hex_ac.Thm_RHX1000000_Run_E24_blk9
import Theorems.hex_32.hex_18.Thm_RHX1000000_Run_E24_run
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

namespace RHX1000000.Edge.P24
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 24) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E24.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 24) (RHX1000000.Edge.E.pc 24) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (24 + 1)) (RHX1000000.Edge.E.pc 24) = true := by decide +kernel
end RHX1000000.Edge.P24

theorem RHX1000000.Edge.piece_24 : H11K.pieceJ RHX1000000.Edge.E 24 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P24.ok RHX1000000.Edge.P24.i1 RHX1000000.Edge.P24.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 24 = true := by
  apply RHX1000000.Edge.piece_24 <;> assumption
