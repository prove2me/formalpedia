-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinPol.finite_pairs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:58:28.457479+00:00
-- url     : https://prove2.me/submissions/7dbd4bfe-a7f5-4801-bc77-c0bf26029417

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_60.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEllipticCharpolyCompactSectionStatement
import Definitions.hex_c7.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemProdOfMemTsupport
import Theorems.hex_7b.hex_3c.Thm_GlobalTheory_CompanionTheory_FinPol_continuous_nrmL
import Theorems.hex_6f.hex_20.Thm_GlobalTheory_CompanionTheory_FinPol_nrmL_mem_KGL
import Theorems.hex_7e.hex_a6.Thm_GlobalTheory_CompanionTheory_FinPol_mem_prod_of_mem_tsupport
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_81.hex_8b.Thm_GlobalTheory_T_finite_ellipticCharpoly_compact_section
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinPol
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.FinPol
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ (a b : ℕ) (S : Set (Pl E)), IsSection S → ∀ φ : ∀ w : Pl E, GLw a w × GLw b w → ℂ, (∀ w, HasCompactSupport (φ w)) → (∀ᶠ w in cofinite, φ w = (((GlobalTheory.LFun.KGL w a).prod (GlobalTheory.LFun.KGL w b)) : Set (GLw a w × GLw b w)).indicator 1) → {p : E[X] × E[X] | p.1 ∈ Ell E a ∧ p.2 ∈ Ell E b ∧ ∀ w ∈ S, ∃ y : GLw a w × GLw b w, φ w y ≠ 0 ∧ (nrmL a w y.1).val.charpoly = atPl w p.1 ∧ (nrmL b w y.2).val.charpoly = atPl w p.2}.Finite := by
  intro E _ _ _ hU a b S hS φ hc hφ
  let C₁ : ∀ w : Pl E, Set (GLw a w) := fun w => nrmL a w '' (Prod.fst '' tsupport (φ w))
  let C₂ : ∀ w : Pl E, Set (GLw b w) := fun w => nrmL b w '' (Prod.snd '' tsupport (φ w))
  have hC₁ : ∀ w, IsCompact (C₁ w) := fun w =>
    ((hc w).isCompact.image continuous_fst).image (continuous_nrmL hU a w)
  have hC₂ : ∀ w, IsCompact (C₂ w) := fun w =>
    ((hc w).isCompact.image continuous_snd).image (continuous_nrmL hU b w)
  have hK₁ : ∀ᶠ w in cofinite, C₁ w ⊆ GlobalTheory.LFun.KGL w a := by
    filter_upwards [hφ] with w hw
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [hw] at hy
    exact nrmL_mem_KGL hU a w (mem_prod_of_mem_tsupport hU a b w hy).1
  have hK₂ : ∀ᶠ w in cofinite, C₂ w ⊆ GlobalTheory.LFun.KGL w b := by
    filter_upwards [hφ] with w hw
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [hw] at hy
    exact nrmL_mem_KGL hU b w (mem_prod_of_mem_tsupport hU a b w hy).2
  refine ((GlobalTheory.T.finite_ellipticCharpoly_compact_section E a S hS C₁ hC₁ hK₁).prod (GlobalTheory.T.finite_ellipticCharpoly_compact_section E b S hS C₂ hC₂ hK₂)).subset ?_
  rintro p ⟨h₁, h₂, h⟩
  refine ⟨⟨h₁, fun w hw => ?_⟩, ⟨h₂, fun w hw => ?_⟩⟩
  · obtain ⟨y, hy, e₁, -⟩ := h w hw
    exact ⟨_, ⟨y.1, ⟨y, subset_tsupport _ hy, rfl⟩, rfl⟩, e₁⟩
  · obtain ⟨y, hy, -, e₂⟩ := h w hw
    exact ⟨_, ⟨y.2, ⟨y, subset_tsupport _ hy, rfl⟩, rfl⟩, e₂⟩
end GlobalTheory.CompanionTheory.FinPol
