-- Prove2me | solution 1 for GlobalTheory.EtaleCls.classes_mod_rat_norms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:58:56.89164+00:00
-- url     : https://prove2.me/submissions/5e38b795-5743-4286-8732-fa527c8a33ef

import Mathlib
import Definitions.hex_50.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteClassesModuloInvolutionNormsStatement
import Definitions.hex_a9.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormClassFiniteOfReducedRatAlgebraStatement
import Definitions.hex_60.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvolutionNormClassRemoveRationalFactorStatement
import Definitions.hex_df.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClassesFixedUnitsModRatNorms
import Theorems.hex_40.hex_a7.Thm_GlobalTheory_T_exists_finite_classes_modulo_involutionNorms
import Theorems.hex_1c.hex_a7.Thm_GlobalTheory_T_involution_norm_class_remove_rational_factor
import Theorems.hex_72.hex_c7.Thm_GlobalTheory_T_normClassFinite_of_reduced_rat_algebra


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.EtaleCls
namespace GlobalTheory.EtaleCls
theorem _root_.solution : ∀ (E : Type) [CommRing E] [Algebra ℚ E] [FiniteDimensional ℚ E] [IsReduced E] (τ : E ≃ₐ[ℚ] E),
    (∀ x, τ (τ x) = x) → ∀ j : E, IsUnit j → τ j = -j → ∀ S : Finset ℕ, ∃ A : Finset E, ∀ a : E, IsUnit a → τ a = a →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ S → ∃ (c : ℚ) (b x y : E), c ≠ 0 ∧ IsUnit b ∧ a = x * (algebraMap ℚ E c * (b * τ b)) ∧
      algebraMap ℚ E c * (b * τ b) = y * a ∧ ∃ d : ℕ, ¬ ℓ ∣ d ∧ IsIntegral ℤ ((d : E) * x) ∧ IsIntegral ℤ ((d : E) * y)) →
    ∃ a₀ ∈ A, ∃ (r : ℚˣ) (e : Eˣ), a = algebraMap ℚ E (r : ℚ) * ((e : E) * a₀ * τ e) := by
  intro E _ _ _ _ τ hτ _j _ _ S
  obtain ⟨A, hA⟩ := GlobalTheory.T.normClassFinite_of_reduced_rat_algebra GlobalTheory.T.exists_finite_classes_modulo_involutionNorms E τ hτ S
  exact ⟨A, GlobalTheory.T.involution_norm_class_remove_rational_factor E τ S A hA⟩
end GlobalTheory.EtaleCls
