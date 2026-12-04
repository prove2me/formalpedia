-- Prove2me | solution 1 for GlobalTheory.T.spin_tensor_highest_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:31:34.852185+00:00
-- url     : https://prove2.me/submissions/5c05e665-178c-4176-b1ff-53ca0544ecd4

import Mathlib
import Definitions.hex_03.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpinTensorHighestWeight
import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_35.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpinTensorHighestWeightStatement
import Theorems.hex_15.hex_e0.Thm_GlobalTheory_CompanionTheory_RealCount_SpinMap_exists_spin_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (c : Fin n → Fin n → Matrix ι ι ℂ), IsCliff c →
    ∀ q : ι → ℂ, q ≠ 0 → (∀ a, spinM c a a *ᵥ q = ((-(rhoV n a) : ℝ) : ℂ) • q) →
    (∀ a b, a < b → spinM c b a *ᵥ q = 0) →
    ∀ {Z : Type} [AddCommGroup Z] [Module ℂ Z] (E : Fin n → Fin n → Module.End ℂ Z), Formalism.REAL.GlRel E →
    ∀ (ν : Fin n → ℝ) (z : Z), (∀ a, E a a z = ((ν a - rhoV n a : ℝ) : ℂ) • z) →
    (∀ i j : Fin n, (j : ℕ) = i + 1 → ((E i j) ^ 2) z = 0) →
    ∃ φ : (ι → ℂ) →ₗ[ℂ] Z, φ q = z ∧ (∀ a b, a < b → ∀ f, φ (spinM c a b *ᵥ f) = E a b (φ f)) ∧
      ∀ a f, φ (spinM c a a *ᵥ f) = E a a (φ f) - ((ν a : ℝ) : ℂ) • φ f := by
  first | exact @GlobalTheory.CompanionTheory.RealCount.SpinMap.exists_spin_map | exact GlobalTheory.CompanionTheory.RealCount.SpinMap.exists_spin_map | (intros; apply GlobalTheory.CompanionTheory.RealCount.SpinMap.exists_spin_map <;> assumption)
end _root_.GlobalTheory.T
