-- Prove2me | solution 1 for GlobalTheory.T.schwartz_character_seminorm_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:43:26.196222+00:00
-- url     : https://prove2.me/submissions/eba57571-7d3b-45c4-bc70-aab147a54ed6

import Mathlib
import Definitions.hex_99.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzCharacterSeminormBound
import Mathlib
import Definitions.hex_65.hex_fd.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_MetaplecticRepresentation
import Definitions.hex_11.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzCharacterSeminormBoundStatement
import Theorems.hex_15.hex_d7.Thm_GlobalTheory_PhaseLipschitz_seminorm_smulLeft_eChar_sub_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap
open GlobalTheory.Published.Metaplectic
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (p : Seminorm ℂ (SchwartzMap V ℂ)), Continuous p →
    ∃ (q : Seminorm ℂ (SchwartzMap V ℂ)) (M : ℕ), Continuous q ∧ ∀ (L : V →L[ℝ] ℝ) (k : ℝ) (f : SchwartzMap V ℂ),
      p (SchwartzMap.smulLeftCLM ℂ (fun y => GlobalTheory.Published.Metaplectic.eChar (L y + k)) f - f) ≤ (‖L‖ + |k|) * (1 + ‖L‖) ^ M * q f := by
  first | exact @GlobalTheory.PhaseLipschitz.seminorm_smulLeft_eChar_sub_le | exact GlobalTheory.PhaseLipschitz.seminorm_smulLeft_eChar_sub_le | (intros; apply GlobalTheory.PhaseLipschitz.seminorm_smulLeft_eChar_sub_le <;> assumption)
end _root_.GlobalTheory.T
