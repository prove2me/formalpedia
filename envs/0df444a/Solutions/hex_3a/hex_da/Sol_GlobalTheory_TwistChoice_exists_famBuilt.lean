-- Prove2me | solution 1 for GlobalTheory.TwistChoice.exists_famBuilt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:25:31.269264+00:00
-- url     : https://prove2.me/submissions/5b255456-2331-4900-8727-48043db8e701

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_b7.hex_f7.Thm_GlobalTheory_TwistChoice_Follows_exists_good
import Theorems.hex_a5.hex_b8.Thm_GlobalTheory_TwistChoice_Follows_exists_spread
import Theorems.hex_a7.hex_2f.Thm_GlobalTheory_TwistChoice_Follows_trans
import Theorems.hex_98.hex_67.Thm_GlobalTheory_TwistChoice_GoodPack_psiOk
import Theorems.hex_34.hex_3b.Thm_GlobalTheory_TwistChoice_SameField_basic
import Theorems.hex_10.hex_df.Thm_GlobalTheory_TwistChoice_exists_isCharOf
import Theorems.hex_b6.hex_8a.Thm_GlobalTheory_TwistChoice_firstPass_spec
import Theorems.hex_7f.hex_db.Thm_GlobalTheory_TwistChoice_follows_of_sameField
import Theorems.hex_b8.hex_5b.Thm_GlobalTheory_TwistChoice_same_basic
import Theorems.hex_b1.hex_a4.Thm_GlobalTheory_TwistChoice_valuesIn_of_psiOk
import Theorems.hex_4f.hex_4f.Thm_P2M_GlobalTheory_TwistChoice_exists_heq__f789af7baf9d
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
namespace GlobalTheory.TwistChoice
variable {D : D7}
variable {D₀ D₁ : D7} {E₀ : IntegralHeckeForms.XD D₀} {E₁ : IntegralHeckeForms.XD D₁} {E : IntegralHeckeForms.XD D}
theorem exists_madeFrom {𝒬 : ∀ D : D7, NChoice D → IntegralHeckeForms.XD D → Prop} {N₀ : D₀.ntw.Tw → ℕ} {A : Finset ℕ}
    (hI : FirstInputs D₀ E₀ N₀) (h : TwoSteps (RebuildTied 𝒬) A D₀ E₀) :
    ∃ (D : D7) (C : NChoice D) (E : IntegralHeckeForms.XD D), 𝒬 D C E ∧ NChTie D C ∧ IsGalois ℚ ↥D.LL0 ∧ MadeFrom D₀ E₀ N₀ A D C E := by
  obtain ⟨hs, hg⟩ := firstPass_spec hI A
  obtain ⟨D₁, E₁, h1, hG, hc, hz, hR⟩ := h _ hs
  obtain ⟨t, sd, ht, hsd⟩ := h1.exists_spread hG hc hs
  obtain ⟨N, S, hN⟩ := h1.exists_good N₀ (firstPass D₀ E₀ N₀ A).1
  have hgood : GoodData ⟨E₁, N, S⟩ t sd := fun w =>
    let ⟨p, hp, h2⟩ := ht w
    ⟨(hsd w).1, (hsd w).2.1, (hsd w).2.2, hN p _ h2 (hg p hp)⟩
  obtain ⟨ψ, hψ⟩ := exists_isCharOf hG hgood fun w => by
    obtain ⟨p, hp, h2⟩ := ht w
    obtain ⟨-, -, -, f1, f2⟩ := same_basic h1.1.gal h1.1.set h1.1.frm
    refine valuesIn_of_psiOk (hgood w).2.2.2.psiOk ?_
    rw [← (f1 _ _ h2).2.2.1, ← (f2 _ _ (f1 _ _ h2).1).1]
    exact hz p hp
  obtain ⟨D, C, E, h2, h3, h4, h5, h6, h7⟩ := hR t sd ψ ht hsd hψ
  obtain ⟨e1, e2, -, -, e3⟩ := h4.basic h3.gal h3.set
  refine ⟨D, C, E, h2, h6, e2 hG, h1.trans (follows_of_sameField h3 h4 h5), fun w hw => ?_⟩
  obtain ⟨w₁, h₁⟩ := exists_heq' e1 w
  have hw₁ := (h4.tw _ _ h₁).2 hw
  obtain ⟨p, hp, h8⟩ := ht ⟨w₁, hw₁⟩
  refine ⟨⟨p, hp, h8.trans (h7 ⟨w₁, hw₁⟩ w h₁).1⟩, fun hne => ?_⟩
  rw [← (h7 ⟨w₁, hw₁⟩ w h₁).2, ← (h7 (TwPl.conj ⟨w₁, hw₁⟩) _ (e3 _ _ h₁).1).2]
  exact (hsd ⟨w₁, hw₁⟩).2.2 fun h => hne (eq_of_heq ((e3 _ _ h₁).1.symm.trans ((heq_of_eq h).trans h₁)))
end GlobalTheory.TwistChoice
end
end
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
theorem solution {𝒞 : FamClass} {eps x0 : ℝ} {J : ℝ → Type} {𝒬 : ∀ x, J x → ∀ D : D7, NChoice D → IntegralHeckeForms.XD D → Prop}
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
