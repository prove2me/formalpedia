-- Prove2me | solution 1 for RHX1000000.Run.E21.blk9
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T02:50:44.442308+00:00
-- url     : https://prove2.me/submissions/a01d9d49-3306-4b09-aac4-bfa10ad555b0

import Definitions.hex_1a.hex_2a.Def_RHX1E6_RunE21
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

namespace RHX1000000.Run.E21
theorem c55 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨43, 0, 32, 2 ^ 2048, 256⟩ : ArbEcon.Off.OCfg) 5000 S54) S55 = true := by decide +kernel
theorem c56 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨43, 0, 32, 2 ^ 2048, 256⟩ : ArbEcon.Off.OCfg) 5000 S55) S56 = true := by decide +kernel
theorem c57 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨43, 0, 32, 2 ^ 2048, 256⟩ : ArbEcon.Off.OCfg) 5000 S56) S57 = true := by decide +kernel
theorem c58 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨43, 0, 32, 2 ^ 2048, 256⟩ : ArbEcon.Off.OCfg) 5000 S57) S58 = true := by decide +kernel
theorem c59 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨43, 0, 32, 2 ^ 2048, 256⟩ : ArbEcon.Off.OCfg) 5000 S58) S59 = true := by decide +kernel
theorem c60 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨43, 0, 32, 2 ^ 2048, 256⟩ : ArbEcon.Off.OCfg) 4998 S59) S60 = true := by decide +kernel

theorem blk9 : runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨43, 0, 32, 2 ^ 2048, 256⟩ : ArbEcon.Off.OCfg) 29998 S54 = S60 := by
  have h55 := RHX.stoBeq_eq c55
  have h56 := RHX.runO_chain _ _ (a := 5000) (b := 5000) h55 (RHX.stoBeq_eq c56)
  have h57 := RHX.runO_chain _ _ (a := 10000) (b := 5000) h56 (RHX.stoBeq_eq c57)
  have h58 := RHX.runO_chain _ _ (a := 15000) (b := 5000) h57 (RHX.stoBeq_eq c58)
  have h59 := RHX.runO_chain _ _ (a := 20000) (b := 5000) h58 (RHX.stoBeq_eq c59)
  have h60 := RHX.runO_chain _ _ (a := 25000) (b := 4998) h59 (RHX.stoBeq_eq c60)
  exact h60

end RHX1000000.Run.E21
open ArbEcon.Off RHX1000000 RHX1000000.Run RHX1000000.Run.E21 in
theorem solution : runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨43, 0, 32, 2 ^ 2048, 256⟩ : ArbEcon.Off.OCfg) 29998 S54 = S60 := by
  apply RHX1000000.Run.E21.blk9 <;> assumption
