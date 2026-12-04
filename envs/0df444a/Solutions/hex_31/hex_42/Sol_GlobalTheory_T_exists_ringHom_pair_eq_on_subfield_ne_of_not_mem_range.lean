-- Prove2me | solution 1 for GlobalTheory.T.exists_ringHom_pair_eq_on_subfield_ne_of_not_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:59:54.269229+00:00
-- url     : https://prove2.me/submissions/55562fdc-7c8b-4089-b9ad-11d247f91b46

import Mathlib
import Definitions.hex_fe.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbeddingsAgreeOnSubfieldNe
import Mathlib
import Definitions.hex_ab.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroForallComplexPointExtend
import Definitions.hex_09.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EqZeroOfForallLTensorEqZero
import Definitions.hex_37.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbeddingsAgreeOnSubfieldNeStatement
import Theorems.hex_a6.hex_17.Thm_GlobalTheory_exists_embeddings_agree_on_subfield_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] [CharZero L] (a : Ω), a ∉ Set.range (algebraMap L Ω) → ∃ (F : Type) (_ : Field F) (i₁ i₂ : Ω →+* F), i₁.comp (algebraMap L Ω) = i₂.comp (algebraMap L Ω) ∧ i₁ a ≠ i₂ a := by
  first | exact @GlobalTheory.exists_embeddings_agree_on_subfield_ne | exact GlobalTheory.exists_embeddings_agree_on_subfield_ne | (intros; apply GlobalTheory.exists_embeddings_agree_on_subfield_ne <;> assumption)
end _root_.GlobalTheory.T
