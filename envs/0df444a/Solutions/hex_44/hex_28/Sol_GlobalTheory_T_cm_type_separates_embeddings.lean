-- Prove2me | solution 1 for GlobalTheory.T.cm_type_separates_embeddings
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:09:51.11792+00:00
-- url     : https://prove2.me/submissions/88819d57-2ede-4030-8d95-579902051dbb

import Mathlib
import Definitions.hex_81.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeSeparatesEmbeddings
import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_21.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeSeparatesEmbeddingsStatement
import Theorems.hex_86.hex_47.Thm_GlobalTheory_CMSep_exists_int_ne
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CMVal GlobalTheory.LatJet
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (I : Type) (φ : I → E →+* ℂ), IsCMType φ →
    ∀ i k, i ≠ k → ∃ a : 𝓞 (FR E), φ i ((a : FR E) : E) ≠ φ k ((a : FR E) : E) := by
  first | exact @GlobalTheory.CMSep.exists_int_ne | exact GlobalTheory.CMSep.exists_int_ne | (intros; apply GlobalTheory.CMSep.exists_int_ne <;> assumption)
end _root_.GlobalTheory.T
