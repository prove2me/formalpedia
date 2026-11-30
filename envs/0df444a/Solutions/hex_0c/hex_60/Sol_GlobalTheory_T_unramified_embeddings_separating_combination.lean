-- Prove2me | solution 1 for GlobalTheory.T.unramified_embeddings_separating_combination
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:21:10.688558+00:00
-- url     : https://prove2.me/submissions/81b75398-958f-4eef-9e95-3eddc022ec24

import Mathlib
import Definitions.hex_cd.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedEmbeddingsSeparatingCombination
import Mathlib
import Definitions.hex_08.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedEmbeddingsSeparatingCombinationStatement
import Theorems.hex_48.hex_ca.Thm_GlobalTheory_exists_integral_idempotent_of_not_dvd_discr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] (p : ℕ), p.Prime → ‖(p : C)‖ < 1 → ¬ p ∣ (NumberField.discr E).natAbs → ∀ σ : E →+* C, ∃ (n : ℕ) (a : Fin n → 𝓞 E) (c : Fin n → C), (∀ j, ‖c j‖ ≤ 1) ∧ ∑ j, c j * σ (a j : E) = 1 ∧ ∀ φ : E →+* C, φ ≠ σ → ∑ j, c j * φ (a j : E) = 0 := by
  first | exact @GlobalTheory.exists_integral_idempotent_of_not_dvd_discr | exact GlobalTheory.exists_integral_idempotent_of_not_dvd_discr | (intros; apply GlobalTheory.exists_integral_idempotent_of_not_dvd_discr <;> assumption)
end _root_.GlobalTheory.T
