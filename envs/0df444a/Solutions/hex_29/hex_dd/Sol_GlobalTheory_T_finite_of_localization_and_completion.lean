-- Prove2me | solution 1 for GlobalTheory.T.finite_of_localization_and_completion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:31:53.139969+00:00
-- url     : https://prove2.me/submissions/85e53a52-359c-4213-a1ff-bdde21805c49

import Mathlib
import Definitions.hex_ca.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfLocalizationAndCompletion
import Mathlib
import Definitions.hex_18.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfLocalizationAndCompletionStatement
import Theorems.hex_9d.hex_cb.Thm_GlobalTheory_module_finite_of_localization_of_completion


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
theorem _root_.solution : ∀ (A : Type) [CommRing A] (f : A),
  (∀ (Q : Type) [AddCommGroup Q] [Module A Q], (∀ q : Q, ∃ k : ℕ, f ^ k • q = 0) →
    Subsingleton (TensorProduct A (AdicCompletion (Ideal.span {f}) A) Q) → Subsingleton Q) →
  ∀ (N : Type) [AddCommGroup N] [Module A N],
  Module.Finite (Localization.Away f) (LocalizedModule (Submonoid.powers f) N) →
  Module.Finite (AdicCompletion (Ideal.span {f}) A) (TensorProduct A (AdicCompletion (Ideal.span {f}) A) N) →
  Module.Finite A N := by
  first | exact @GlobalTheory.module_finite_of_localization_of_completion | exact GlobalTheory.module_finite_of_localization_of_completion | (intros; apply GlobalTheory.module_finite_of_localization_of_completion <;> assumption)
end _root_.GlobalTheory.T
