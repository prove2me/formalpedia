-- Prove2me | solution 1 for GlobalTheory.T.localization_maximalIdeal_eq_span_nilpotent_artinian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:32:51.62492+00:00
-- url     : https://prove2.me/submissions/e472e504-437b-43e6-9efd-a4cbcb30290f

import Mathlib
import Definitions.hex_b6.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationMaximalIdealEqSpanNilpotentArtinian
import Mathlib
import Definitions.hex_e5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationMaximalIdealEqSpanNilpotentArtinianStatement
import Theorems.hex_38.hex_0a.Thm_GlobalTheory_localization_maximalIdeal_eq_span_of_nilpotent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : Type) [CommRing D] [IsArtinianRing D] (x : D), IsNilpotent x → IsReduced (D ⧸ Ideal.span {x}) → ∀ (P : Ideal D) [P.IsMaximal], IsLocalRing.maximalIdeal (Localization.AtPrime P) = Ideal.span {algebraMap D (Localization.AtPrime P) x} := by
  first | exact @GlobalTheory.localization_maximalIdeal_eq_span_of_nilpotent | exact GlobalTheory.localization_maximalIdeal_eq_span_of_nilpotent | (intros; apply GlobalTheory.localization_maximalIdeal_eq_span_of_nilpotent <;> assumption)
end _root_.GlobalTheory.T
