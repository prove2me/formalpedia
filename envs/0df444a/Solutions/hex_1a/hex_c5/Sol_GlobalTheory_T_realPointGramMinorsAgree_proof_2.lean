-- Prove2me | solution 2 for GlobalTheory.T.realPointGramMinorsAgree_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:23:49.601483+00:00
-- url     : https://prove2.me/submissions/dd66c1cf-bc51-42e4-a4e7-788b811f5c8b

import Mathlib
import Definitions.hex_fb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointGramMinorsAgreeProof
import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_6c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointGramMinorsAgreeProofStatement
import Theorems.hex_99.hex_e5.Thm_GlobalTheory_TypeAsm_gramC_holds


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
theorem _root_.solution : GlobalTheory.TypeAsm.GramC := by
  first | exact @GlobalTheory.TypeAsm.gramC_holds | exact GlobalTheory.TypeAsm.gramC_holds | (intros; apply GlobalTheory.TypeAsm.gramC_holds <;> assumption)
end _root_.GlobalTheory.T
