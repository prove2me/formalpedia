-- Prove2me | solution 1 for GlobalTheory.T.isReduced_quot_tensor_of_reduced_mod_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:39:34.686336+00:00
-- url     : https://prove2.me/submissions/5fe6a2af-86f6-4605-a9f6-bf0a370b38f5

import Mathlib
import Definitions.hex_5d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedQuotTensorOfReducedModP
import Mathlib
import Definitions.hex_ef.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedQuotTensorOfReducedModPStatement
import Theorems.hex_19.hex_f0.Thm_GlobalTheory_reduced_quot_tensor_of_reduced_modp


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
theorem _root_.solution : ∀ (O : Type) [CommRing O] (k : Type) [Field k] (p : ℕ) (ϖ : O), (p : k) = 0 → IsReduced (k ⊗[ℤ] (O ⧸ Ideal.span {(p : O), ϖ})) → IsReduced ((k ⊗[ℤ] O) ⧸ Ideal.span {(1 : k) ⊗ₜ[ℤ] ϖ}) := by
  first | exact @GlobalTheory.reduced_quot_tensor_of_reduced_modp | exact GlobalTheory.reduced_quot_tensor_of_reduced_modp | (intros; apply GlobalTheory.reduced_quot_tensor_of_reduced_modp <;> assumption)
end _root_.GlobalTheory.T
