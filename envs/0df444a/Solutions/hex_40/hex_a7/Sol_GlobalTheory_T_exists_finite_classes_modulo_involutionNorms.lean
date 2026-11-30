-- Prove2me | solution 1 for GlobalTheory.T.exists_finite_classes_modulo_involutionNorms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:53:18.00993+00:00
-- url     : https://prove2.me/submissions/92ee7d94-ea80-4846-a7f1-836c8e0caf94

import Mathlib
import Definitions.hex_7f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteClassesModuloInvolutionNorms
import Mathlib
import Definitions.hex_50.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteClassesModuloInvolutionNormsStatement
import Theorems.hex_ca.hex_ad.Thm_GlobalTheory_FixNormField_fixed_classes_mod_norms


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (τ : K ≃+* K), (∀ x, τ (τ x) = x) → ∀ S : Finset ℕ,
    ∃ M : Finset K, ∀ a : K, a ≠ 0 → τ a = a →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ S → ∃ (b x y : K), b ≠ 0 ∧ a = x * (b * τ b) ∧ b * τ b = y * a ∧
      ∃ d : ℕ, ¬ ℓ ∣ d ∧ IsIntegral ℤ ((d : K) * x) ∧ IsIntegral ℤ ((d : K) * y)) →
    ∃ m ∈ M, ∃ e : K, e ≠ 0 ∧ a = e * m * τ e := by
  first | (exact @GlobalTheory.FixNormField.fixed_classes_mod_norms) | (exact GlobalTheory.FixNormField.fixed_classes_mod_norms) | (intros; apply GlobalTheory.FixNormField.fixed_classes_mod_norms  <;> assumption)
end _root_.GlobalTheory.T
