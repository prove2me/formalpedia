-- Prove2me | solution 2 for GlobalTheory.TwistChoice.exists_famBuilt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:38:26.756198+00:00
-- url     : https://prove2.me/submissions/7225079a-1d9b-40e0-b4f9-958acbe392be

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_18.hex_1d.Thm_GlobalTheory_TwistChoice_exists_madeFrom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7}
variable {D₀ D₁ : D7} {E₀ : IntegralHeckeForms.XD D₀} {E₁ : IntegralHeckeForms.XD D₁} {E : IntegralHeckeForms.XD D}
namespace GlobalTheory.TwistChoice
theorem _root_.solution {𝒞 : FamClass} {eps x0 : ℝ} {J : ℝ → Type} {𝒬 : ∀ x, J x → ∀ D : D7, NChoice D → IntegralHeckeForms.XD D → Prop}
    (h : ∀ x, x0 ≤ x → ∀ j, ∃ (D₀ : D7) (E₀ : IntegralHeckeForms.XD D₀) (N₀ : D₀.ntw.Tw → ℕ) (A : Finset ℕ),
      FirstInputs D₀ E₀ N₀ ∧ TwoSteps (RebuildTied (𝒬 x j)) A D₀ E₀) (h' : Assembles 𝒞 eps x0 J 𝒬) :
    ∃ Fm : FamP eps, 𝒞 Fm ∧ FamBuilt Fm := by
  have h1 : ∀ x, x0 ≤ x → ∀ j, ∃ s : Σ D : D7, NChoice D × IntegralHeckeForms.XD D, (𝒬 x j s.1 s.2.1 s.2.2 ∧ NChTie s.1 s.2.1) ∧
      ∃ (D₀ : D7) (E₀ : IntegralHeckeForms.XD D₀) (N₀ : D₀.ntw.Tw → ℕ) (A : Finset ℕ),
        FirstInputs D₀ E₀ N₀ ∧ MadeFrom D₀ E₀ N₀ A s.1 s.2.1 s.2.2 := fun x hx j => by
    obtain ⟨D₀, E₀, N₀, A, h2, h3⟩ := h x hx j
    obtain ⟨D, C, E, h4, h5, -, h6⟩ := exists_madeFrom h2 h3
    exact ⟨⟨D, C, E⟩, ⟨h4, h5⟩, D₀, E₀, N₀, A, h2, h6⟩
  choose s hs hs' using h1
  obtain ⟨Fm, h2, x1, h3⟩ := h' s hs
  refine ⟨Fm, h2, x1, fun x hx1 hx i => ?_⟩
  obtain ⟨h4, j, h5⟩ := h3 x hx1 hx i
  have h6 := hs' x h4 j
  rw [h5] at h6
  exact h6
end GlobalTheory.TwistChoice
