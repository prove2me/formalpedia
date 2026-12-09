-- Prove2me | solution 1 for RHX1000000.Slab.cell_00
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T08:27:15.655868+00:00
-- url     : https://prove2.me/submissions/e96a784b-594f-4b3b-8b58-83584479409e

import Definitions.hex_69.hex_82.Def_RHX_Slab1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_f3.hex_87.Thm_RHX1000000_Run_C00_blk0
import Theorems.hex_87.hex_9c.Thm_RHX1000000_Run_C00_blk1
import Theorems.hex_e7.hex_ae.Thm_RHX1000000_Run_C00_blk2
import Theorems.hex_cb.hex_98.Thm_RHX1000000_Run_C00_blk3
import Theorems.hex_60.hex_81.Thm_RHX1000000_Run_C00_blk4
import Theorems.hex_0e.hex_7d.Thm_RHX1000000_Run_C00_blk5
import Theorems.hex_04.hex_cd.Thm_RHX1000000_Run_C00_blk6
import Theorems.hex_66.hex_dc.Thm_RHX1000000_Run_C00_blk7
import Theorems.hex_ce.hex_26.Thm_RHX1000000_Run_C00_blk8
import Theorems.hex_15.hex_6b.Thm_RHX1000000_Run_C00_blk9
import Theorems.hex_9f.hex_47.Thm_RHX1000000_Run_C00_run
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

namespace RHX1000000.Slab.C00
end RHX1000000.Slab.C00

theorem RHX1000000.Slab.cell_00 : Arb4.cellOK RHX1000000.Slab.S 0 = true :=
  RHX.cellOK_of_run _ _ _ RHX1000000.Run.C00.run (by decide +kernel)
open ArbEcon.Off in
theorem solution : Arb4.cellOK RHX1000000.Slab.S 0 = true := by
  apply RHX1000000.Slab.cell_00 <;> assumption
