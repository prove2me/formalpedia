-- Prove2me | solution 1 for RHX1000000.Run.E14.blk0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T02:05:23.180075+00:00
-- url     : https://prove2.me/submissions/a32bee17-5f53-4e35-bdcc-9196b5303618

import Definitions.hex_a9.hex_ca.Def_RHX1E6_RunE14
import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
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

namespace RHX1000000.Run.E14
theorem c1 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨25, 0, 16, 2 ^ 1024, 256⟩ : ArbEcon.Off.OCfg) 5000 (StO.init (ArbEcon.OrderK.cfg64 1000000 0) 5)) S1 = true := by decide +kernel
theorem c2 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨25, 0, 16, 2 ^ 1024, 256⟩ : ArbEcon.Off.OCfg) 5000 S1) S2 = true := by decide +kernel
theorem c3 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨25, 0, 16, 2 ^ 1024, 256⟩ : ArbEcon.Off.OCfg) 5000 S2) S3 = true := by decide +kernel
theorem c4 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨25, 0, 16, 2 ^ 1024, 256⟩ : ArbEcon.Off.OCfg) 5000 S3) S4 = true := by decide +kernel
theorem c5 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨25, 0, 16, 2 ^ 1024, 256⟩ : ArbEcon.Off.OCfg) 5000 S4) S5 = true := by decide +kernel
theorem c6 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨25, 0, 16, 2 ^ 1024, 256⟩ : ArbEcon.Off.OCfg) 5000 S5) S6 = true := by decide +kernel

theorem blk0 : runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨25, 0, 16, 2 ^ 1024, 256⟩ : ArbEcon.Off.OCfg) 30000 (StO.init (ArbEcon.OrderK.cfg64 1000000 0) 5) = S6 := by
  have h1 := RHX.stoBeq_eq c1
  have h2 := RHX.runO_chain _ _ (a := 5000) (b := 5000) h1 (RHX.stoBeq_eq c2)
  have h3 := RHX.runO_chain _ _ (a := 10000) (b := 5000) h2 (RHX.stoBeq_eq c3)
  have h4 := RHX.runO_chain _ _ (a := 15000) (b := 5000) h3 (RHX.stoBeq_eq c4)
  have h5 := RHX.runO_chain _ _ (a := 20000) (b := 5000) h4 (RHX.stoBeq_eq c5)
  have h6 := RHX.runO_chain _ _ (a := 25000) (b := 5000) h5 (RHX.stoBeq_eq c6)
  exact h6

end RHX1000000.Run.E14
open ArbEcon.Off RHX1000000 RHX1000000.Run RHX1000000.Run.E14 in
theorem solution : runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨25, 0, 16, 2 ^ 1024, 256⟩ : ArbEcon.Off.OCfg) 30000 (StO.init (ArbEcon.OrderK.cfg64 1000000 0) 5) = S6 := by
  apply RHX1000000.Run.E14.blk0 <;> assumption
