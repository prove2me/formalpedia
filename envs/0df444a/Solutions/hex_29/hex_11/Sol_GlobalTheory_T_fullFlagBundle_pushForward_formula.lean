-- Prove2me | solution 1 for GlobalTheory.T.fullFlagBundle_pushForward_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:59:44.113701+00:00
-- url     : https://prove2.me/submissions/893f8a23-5d36-4393-abf6-7efb06af19b0

import Mathlib
import Definitions.hex_0f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFlagBundlePushForwardFormula
import Definitions.hex_5a.hex_af.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordProportionality_1c657ce3df292e7e
import Definitions.hex_af.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFlagBundlePushForwardFormulaStatement
import Theorems.hex_a3.hex_34.Thm_GlobalTheory_FlagPushProof_flagPushForward


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.FlagPushForward := by
  first | exact @GlobalTheory.FlagPushProof.flagPushForward | exact GlobalTheory.FlagPushProof.flagPushForward | (intros; apply GlobalTheory.FlagPushProof.flagPushForward <;> assumption)
end _root_.GlobalTheory.T
