-- Prove2me | solution 1 for RHX1000000.Run.E66.run
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T07:42:01.54368+00:00
-- url     : https://prove2.me/submissions/97938e1d-a9a9-4ab9-8ca2-d99b36fc29c5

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

namespace RHX1000000.Run.E66

theorem run : runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨0, 5, 8, 2 ^ 512, 256⟩ : ArbEcon.Off.OCfg) 299998 (StO.init (ArbEcon.OrderK.cfg64 1000000 0) 5) = S60 := by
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

end RHX1000000.Run.E66
open ArbEcon.Off RHX1000000 RHX1000000.Run RHX1000000.Run.E66 in
theorem solution : runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨0, 5, 8, 2 ^ 512, 256⟩ : ArbEcon.Off.OCfg) 299998 (StO.init (ArbEcon.OrderK.cfg64 1000000 0) 5) = S60 := by
  apply RHX1000000.Run.E66.run <;> assumption
