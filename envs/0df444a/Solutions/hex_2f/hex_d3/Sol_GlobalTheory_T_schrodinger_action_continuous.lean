-- Prove2me | solution 1 for GlobalTheory.T.schrodinger_action_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:17:46.433244+00:00
-- url     : https://prove2.me/submissions/adc6f0bc-7feb-45bb-b76c-ceaa6f66c943

import Mathlib
import Definitions.hex_b3.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerActionContinuous
import Mathlib
import Definitions.hex_6d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRApply
import Definitions.hex_d3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTranslationSeminormBound
import Definitions.hex_d3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerActionContinuousStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_9a.hex_3e.Thm_GlobalTheory_SchrPairing_continuous_schrSch


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {P : V → V → ℝ} (hP : GlobalTheory.ArchUniq.IsPairing P) (f : 𝓢(V, ℂ)), Continuous fun w : V × V => GlobalTheory.SchrPairing.schrSch hP w f := by
  first | exact @GlobalTheory.SchrPairing.continuous_schrSch | exact GlobalTheory.SchrPairing.continuous_schrSch | (intros; apply GlobalTheory.SchrPairing.continuous_schrSch <;> assumption)
end _root_.GlobalTheory.T
