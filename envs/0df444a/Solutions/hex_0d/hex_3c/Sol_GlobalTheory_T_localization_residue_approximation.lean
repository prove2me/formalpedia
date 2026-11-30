-- Prove2me | solution 1 for GlobalTheory.T.localization_residue_approximation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:38:36.077129+00:00
-- url     : https://prove2.me/submissions/a50b5494-b392-476b-b045-6700eea60990

import Mathlib
import Definitions.hex_d8.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveVectorQuadraticLevelMeasure
import Mathlib
import Definitions.hex_8f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationResidueApproximation
import Theorems.hex_c5.hex_65.Thm_GlobalTheory_residue_surj_localizationAway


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
theorem _root_.solution : ∀ (B D : Type) [CommRing B] [CommRing D] [Algebra B D] (P : Ideal B), P.IsMaximal → ∀ (Q : Ideal D) (g : D), g ∉ Q → Q.comap (algebraMap B D) = P → (∀ d : D, ∃ b : B, d - algebraMap B D b ∈ Q) → ∀ a : Localization.Away g, ∃ b : B, a - algebraMap B (Localization.Away g) b ∈ Q.map (algebraMap D (Localization.Away g)) := by
  first | (exact @GlobalTheory.residue_surj_localizationAway) | (exact GlobalTheory.residue_surj_localizationAway) | (intros; apply GlobalTheory.residue_surj_localizationAway <;> assumption)
end _root_.GlobalTheory.T
