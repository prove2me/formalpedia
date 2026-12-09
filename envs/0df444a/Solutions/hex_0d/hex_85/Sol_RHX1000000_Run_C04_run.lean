-- Prove2me | solution 1 for RHX1000000.Run.C04.run
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T08:52:42.423796+00:00
-- url     : https://prove2.me/submissions/92e05fff-4290-4d24-878f-9159a034fa2c

import Theorems.hex_a2.hex_24.Thm_RHX1000000_Run_C04_blk0
import Theorems.hex_19.hex_8f.Thm_RHX1000000_Run_C04_blk1
import Theorems.hex_b5.hex_ed.Thm_RHX1000000_Run_C04_blk2
import Theorems.hex_fa.hex_2d.Thm_RHX1000000_Run_C04_blk3
import Theorems.hex_ee.hex_8b.Thm_RHX1000000_Run_C04_blk4
import Theorems.hex_1a.hex_6c.Thm_RHX1000000_Run_C04_blk5
import Theorems.hex_4c.hex_a8.Thm_RHX1000000_Run_C04_blk6
import Theorems.hex_9d.hex_4d.Thm_RHX1000000_Run_C04_blk7
import Theorems.hex_40.hex_4e.Thm_RHX1000000_Run_C04_blk8
import Theorems.hex_ca.hex_3b.Thm_RHX1000000_Run_C04_blk9
import Theorems.hex_93.hex_54.Thm_RHX_accBeq_eq
import Theorems.hex_05.hex_a8.Thm_RHX_accsBeq_eq
import Theorems.hex_22.hex_be.Thm_RHX_boxOK_of_run
import Theorems.hex_fd.hex_63.Thm_RHX_cellOK_of_run
import Theorems.hex_14.hex_7a.Thm_RHX_pieceOK_of_run
import Theorems.hex_71.hex_2a.Thm_RHX_runO_add
import Theorems.hex_4a.hex_49.Thm_RHX_runO_chain
import Theorems.hex_ae.hex_a7.Thm_RHX_runO_succ
import Theorems.hex_4e.hex_19.Thm_RHX_stoBeq_eq
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open ArbEcon.Off

namespace RHX1000000.Run.C04

theorem run : runO (ArbEcon.OrderK.cfg64 16384000025 14) (⟨29, 0, 40, 2 ^ 2560, 256⟩ : ArbEcon.Off.OCfg) 299999 (StO.init (ArbEcon.OrderK.cfg64 16384000025 14) 5) = S60 := by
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

end RHX1000000.Run.C04
open ArbEcon.Off RHX1000000 RHX1000000.Run RHX1000000.Run.C04 in
theorem solution : runO (ArbEcon.OrderK.cfg64 16384000025 14) (⟨29, 0, 40, 2 ^ 2560, 256⟩ : ArbEcon.Off.OCfg) 299999 (StO.init (ArbEcon.OrderK.cfg64 16384000025 14) 5) = S60 := by
  apply RHX1000000.Run.C04.run <;> assumption
