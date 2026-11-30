-- Prove2me | solution 1 for GlobalTheory.T.projective_split_modulo_element
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:28:30.600278+00:00
-- url     : https://prove2.me/submissions/3767c666-3c3a-4b8f-9304-6f2876a2f269

import Mathlib
import Definitions.hex_48.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjectiveSplitModuloElement
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_16.hex_75.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjectiveSplitModuloElementStatement
import Theorems.hex_08.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_HT_split_exact_mod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Type) [CommRing A] [IsDomain A] (P₁ P₂ : Type) [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁] [Module.Projective A P₁] [AddCommGroup P₂] [Module A P₂] [Module.Finite A P₂] [Module.Projective A P₂] (N : ℕ) (a : A) (i : P₁ →ₗ[A] (Fin N → A)) (r : (Fin N → A) →ₗ[A] P₁) (q : (Fin N → A) →ₗ[A] P₂), Module.finrank A P₁ + Module.finrank A P₂ = N → (∀ w, ∃ w', r (i w) = w + a • w') → (∀ y, ∃ x y', y = q x + a • y') → (∀ w, ∃ y, q (i w) = a • y) → ∀ x, (∃ y, q x = a • y) → ∃ w x', x = i w + a • x' := by
  first | exact @GlobalTheory.CompanionTheory.Ar.HT.split_exact_mod | exact GlobalTheory.CompanionTheory.Ar.HT.split_exact_mod | (intros; apply GlobalTheory.CompanionTheory.Ar.HT.split_exact_mod <;> assumption)
end _root_.GlobalTheory.T
