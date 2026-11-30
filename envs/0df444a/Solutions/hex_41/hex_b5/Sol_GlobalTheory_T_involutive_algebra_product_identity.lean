-- Prove2me | solution 1 for GlobalTheory.T.involutive_algebra_product_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:55:18.32863+00:00
-- url     : https://prove2.me/submissions/ad7fd5b9-2e13-4f36-9aa1-689d0923d133

import Mathlib
import Definitions.hex_a3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgebraProductIdentity
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_ba.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgebraProductIdentityStatement
import Theorems.hex_1f.hex_9d.Thm_GlobalTheory_UnitLemma_Swap_identity_of_swap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : UQ) (B₁ B₂ : InvAlg K), B₁.g * B₁.σ B₁.g = 1 → B₂.g * B₂.σ B₂.g = 1 → (B₁.P * B₂.P).Separable → IsIntegral K.O B₁.g → IsIntegral K.O B₂.g → (∃ e ∈ Algebra.adjoin K.O ({(B₁.prod B₂).g} : Set (B₁.prod B₂).A), e * e = e ∧ e + (B₁.prod B₂).σ e = 1) → InvAlg.Identity B₁ B₂ := by
  first | exact @GlobalTheory.UnitLemma.Swap.identity_of_swap | exact GlobalTheory.UnitLemma.Swap.identity_of_swap | (intros; apply GlobalTheory.UnitLemma.Swap.identity_of_swap <;> assumption)
end _root_.GlobalTheory.T
