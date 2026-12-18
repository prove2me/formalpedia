-- Prove2me | solution 1 for GlobalTheory.T.flag_statement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T06:55:41.59053+00:00
-- url     : https://prove2.me/submissions/a9dd2c94-25ea-441b-8e4e-ae7427507023

import Mathlib
import Definitions.hex_a8.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagStatementHolds
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_64.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagStatementHoldsStatement
import Theorems.hex_ad.hex_ef.Thm_GlobalTheory_DetHT_FlagNorm_flagSt_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.DetHT
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : FlagSt := by
  first | exact @GlobalTheory.DetHT.FlagNorm.flagSt_holds | exact GlobalTheory.DetHT.FlagNorm.flagSt_holds | (intros; apply GlobalTheory.DetHT.FlagNorm.flagSt_holds <;> assumption)
end _root_.GlobalTheory.T
