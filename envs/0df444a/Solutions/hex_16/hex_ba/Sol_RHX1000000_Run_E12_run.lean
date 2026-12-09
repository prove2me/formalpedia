-- Prove2me | solution 1 for RHX1000000.Run.E12.run
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T02:05:15.213828+00:00
-- url     : https://prove2.me/submissions/6c9e1161-f69e-4489-80dc-7b3c5305c79e

import Theorems.hex_6d.hex_f7.Thm_RHX1000000_Run_E12_blk0
import Theorems.hex_be.hex_87.Thm_RHX1000000_Run_E12_blk1
import Theorems.hex_67.hex_a8.Thm_RHX1000000_Run_E12_blk2
import Theorems.hex_54.hex_b2.Thm_RHX1000000_Run_E12_blk3
import Theorems.hex_ea.hex_c8.Thm_RHX1000000_Run_E12_blk4
import Theorems.hex_d9.hex_a1.Thm_RHX1000000_Run_E12_blk5
import Theorems.hex_d6.hex_7a.Thm_RHX1000000_Run_E12_blk6
import Theorems.hex_bd.hex_ea.Thm_RHX1000000_Run_E12_blk7
import Theorems.hex_fc.hex_d7.Thm_RHX1000000_Run_E12_blk8
import Theorems.hex_7e.hex_3b.Thm_RHX1000000_Run_E12_blk9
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

namespace RHX1000000.Run.E12

theorem run : runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨13, 0, 8, 2 ^ 512, 256⟩ : ArbEcon.Off.OCfg) 299998 (StO.init (ArbEcon.OrderK.cfg64 1000000 0) 5) = S60 := by
  have g0 := blk0
  have g1 := RHX.runO_chain _ _ g0 blk1
  have g2 := RHX.runO_chain _ _ g1 blk2
  have g3 := RHX.runO_chain _ _ g2 blk3
  have g4 := RHX.runO_chain _ _ g3 blk4
  have g5 := RHX.runO_chain _ _ g4 blk5
  have g6 := RHX.runO_chain _ _ g5 blk6
  have g7 := RHX.runO_chain _ _ g6 blk7
  have g8 := RHX.runO_chain _ _ g7 blk8
  have g9 := RHX.runO_chain _ _ g8 blk9
  exact g9

end RHX1000000.Run.E12
open ArbEcon.Off RHX1000000 RHX1000000.Run RHX1000000.Run.E12 in
theorem solution : runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨13, 0, 8, 2 ^ 512, 256⟩ : ArbEcon.Off.OCfg) 299998 (StO.init (ArbEcon.OrderK.cfg64 1000000 0) 5) = S60 := by
  apply RHX1000000.Run.E12.run <;> assumption
