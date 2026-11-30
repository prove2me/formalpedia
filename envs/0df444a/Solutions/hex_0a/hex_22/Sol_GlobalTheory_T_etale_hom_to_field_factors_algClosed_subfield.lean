-- Prove2me | solution 1 for GlobalTheory.T.etale_hom_to_field_factors_algClosed_subfield
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:24:35.792624+00:00
-- url     : https://prove2.me/submissions/68c5b1ea-9765-43a2-9139-9ad00a420cfc

import Mathlib
import Definitions.hex_1a.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleHomToFieldFactorsAlgClosedSubfield
import Mathlib
import Definitions.hex_90.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleHomToFieldFactorsAlgClosedSubfieldStatement
import Theorems.hex_2d.hex_2c.Thm_GlobalTheory_etale_hom_to_field_lands_in_algClosed_subfield


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A B K L : Type) [CommRing A] [IsLocalRing A] [CommRing B] [Algebra A B] [Algebra.Etale A B] [Field K] [IsAlgClosed K] [Field L] (α : A →+* K) (ι : K →+* L) (β : B →+* L), (∀ a ∈ maximalIdeal A, α a = 0) → β.comp (algebraMap A B) = ι.comp α → ∃ ψ : B →+* K, ψ.comp (algebraMap A B) = α ∧ ι.comp ψ = β := by
  first | (exact @GlobalTheory.etale_hom_to_field_lands_in_algClosed_subfield) | (exact GlobalTheory.etale_hom_to_field_lands_in_algClosed_subfield) | (intros; apply GlobalTheory.etale_hom_to_field_lands_in_algClosed_subfield  <;> assumption)
end _root_.GlobalTheory.T
