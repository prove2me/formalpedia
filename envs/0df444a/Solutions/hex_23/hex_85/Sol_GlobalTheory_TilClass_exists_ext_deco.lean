-- Prove2me | solution 1 for GlobalTheory.TilClass.exists_ext_deco
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:29:06.460492+00:00
-- url     : https://prove2.me/submissions/9bcf5244-3c11-475e-9684-7ad1f8876df3

import Mathlib
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelChainSharpColumnValuationOwnChainIff
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesComplexForms
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TilLatticesOfLevel
import Theorems.hex_47.hex_d0.Thm_Formalism_L2_Col_DecoSet_til_class_inj
import Theorems.hex_39.hex_94.Thm_Formalism_L2_Col_DecoSet_til_val
import Theorems.hex_f3.hex_6c.Thm_Formalism_L2_Col_exists_extU_of_fix
import Theorems.hex_fe.hex_d9.Thm_Formalism_L2_Col_til_fix_eLast
import Theorems.hex_48.hex_73.Thm_GlobalTheory_Mem_Col2_sumE_inj
import Theorems.hex_f2.hex_f2.Thm_GlobalTheory_TilClass_glint_of_sumE
import Theorems.hex_b2.hex_8e.Thm_GlobalTheory_TilClass_sumE_pass
import Theorems.hex_ff.hex_1b.Thm_GlobalTheory_TopStep_extGH_apply
import Theorems.hex_f0.hex_7f.Thm_GlobalTheory_TopStep_extUH_val
import Theorems.hex_6b.hex_d6.Thm_GlobalTheory_TopStep_isLiftFr_tilH
import Theorems.hex_45.hex_ae.Thm_GlobalTheory_TopStep_liftFr_spec
import Theorems.hex_95.hex_98.Thm_GlobalTheory_TopStep_redGL_extI
import Theorems.hex_06.hex_8c.Thm_GlobalTheory_TopStep_redGL_passFr
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
section Til
variable {E : Type} [Field E] [NumberField E] [StarRing E] {N n : ℕ} (hN : N = n + 1)
  {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
omit [StarRing E]
end Til
end GlobalTheory.Mem.Col2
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
open GlobalTheory GlobalTheory.TilClass
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open GlobalTheory.TopStep (sumE prH extI redGL)
variable {E : Type} [Field E] [NumberField E] [StarRing E] {N n : ℕ} (hN : N = n + 1)
  {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
variable (hconj : ∀ (τ : E →+* ℂ) (a : E), τ (star a) = starRingEnd ℂ (τ a))
  (hbig : 2 ^ Module.finrank ℚ E < ∏ P ∈ ST, Ideal.absNorm P.asIdeal) {pi : 𝓞 E}
  (hT : ∀ P : ST, cO E pi ∉ P.1.asIdeal) (hG : ∀ w : SG, pi ∉ w.1.asIdeal)
include hconj hbig hT hG
theorem solution (d₁ d₂ : DecoSet E n ∅ SG) (γ : UF E N) (k : GLG E N SG)
    (H : (γ, k) • DecoSet.tilH (ST := ST) hN pi d₁ = DecoSet.tilH (ST := ST) hN pi d₂) :
    ∃ (γ' : UF E n) (h : GLG E n SG), γ = extUH hN γ' ∧ k = extGH hN h ∧ (γ', h) • d₁ = d₂ := by
  have H0 : (DecoSet.tilH (ST := ST) hN pi d₁).1.act γ.1 k = (DecoSet.tilH (ST := ST) hN pi d₂).1 := congrArg Subtype.val H
  obtain ⟨γ', rfl⟩ : ∃ γ' : UF E n, γ = extUH hN γ' := by
    subst hN
    have H1 : (DecoSet.til (ST := ST) pi d₁).1.act γ.1 k = (DecoSet.til (ST := ST) pi d₂).1 := H0
    rw [DecoSet.til_val _ hT hG, DecoSet.til_val _ hT hG] at H1
    exact exists_extU_of_fix γ (til_fix_eLast hconj hbig hT γ.2 H1)
  have key : ∀ w : SG, ∃ h, k w = diagEmb _ (by omega : n ≤ N) h := fun w => by
    have h1 := TopStep.isLiftFr_tilH hN d₁ hT hG w (TopStep.liftFr_spec d₁.2 w) _ (unitOf_val (hG w))
    have h2 := TopStep.isLiftFr_tilH hN d₂ hT hG w (TopStep.liftFr_spec d₂.2 w) _ (unitOf_val (hG w))
    rw [← H0] at h2
    have e : (TopStep.passFr _ k h1 h2).1 = sumE hN ((d₂.1.liftFr w)⁻¹ * γ'.1 * d₁.1.liftFr w) 1 := by
      rw [← sumE_pass hN _ _ _ (unitOf pi), ← TopStep.extUH_val]
      rfl
    have hi := glint_of_sumE hN (e ▸ (TopStep.passFr _ k h1 h2).2)
    refine ⟨redGL n w.1 ⟨_, hi⟩, ?_⟩
    rw [← TopStep.redGL_extI hN, ← TopStep.redGL_passFr _ k h1 h2]
    exact congrArg _ (Subtype.ext e)
  choose h hh using key
  obtain rfl : k = extGH hN h := funext fun w => (hh w).trans (TopStep.extGH_apply hN h w).symm
  refine ⟨γ', h, rfl, rfl, ?_⟩
  subst hN
  obtain ⟨γ'', e, h'⟩ := DecoSet.til_class_inj hconj hbig hT hG d₁ d₂ _ h H
  obtain rfl : γ' = γ'' := Subtype.ext (sumE_inj rfl (t := 1) (by
    rw [← TopStep.extUH_val, ← TopStep.extUH_val]
    exact congrArg Subtype.val e))
  exact h'
