-- Prove2me | solution 1 for RHX1000000.Edge.piece_66
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T07:48:41.214311+00:00
-- url     : https://prove2.me/submissions/49313278-b544-4602-bfe2-3e73ef573f9e

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_fb.hex_57.Thm_RHX1000000_Run_E66_blk0
import Theorems.hex_90.hex_28.Thm_RHX1000000_Run_E66_blk1
import Theorems.hex_0b.hex_da.Thm_RHX1000000_Run_E66_blk2
import Theorems.hex_f0.hex_15.Thm_RHX1000000_Run_E66_blk3
import Theorems.hex_8f.hex_e2.Thm_RHX1000000_Run_E66_blk4
import Theorems.hex_80.hex_74.Thm_RHX1000000_Run_E66_blk5
import Theorems.hex_a0.hex_da.Thm_RHX1000000_Run_E66_blk6
import Theorems.hex_5e.hex_37.Thm_RHX1000000_Run_E66_blk7
import Theorems.hex_ab.hex_7e.Thm_RHX1000000_Run_E66_blk8
import Theorems.hex_0f.hex_00.Thm_RHX1000000_Run_E66_blk9
import Theorems.hex_0f.hex_c9.Thm_RHX1000000_Run_E66_run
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

namespace RHX1000000.Edge.P66
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 66) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E66.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 66) (RHX1000000.Edge.E.pc 66) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (66 + 1)) (RHX1000000.Edge.E.pc 66) = true := by decide +kernel
end RHX1000000.Edge.P66

theorem RHX1000000.Edge.piece_66 : H11K.pieceJ RHX1000000.Edge.E 66 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P66.ok RHX1000000.Edge.P66.i1 RHX1000000.Edge.P66.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 66 = true := by
  apply RHX1000000.Edge.piece_66 <;> assumption
