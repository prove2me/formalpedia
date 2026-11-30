-- Prove2me | Definitions.hex_43.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUlSemisimpleOnLOldSpace
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUlSemisimpleOnLOldSpace
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T17:43:06.392182+00:00
-- url     : https://prove2.me/theorems/43e4e623-8e8b-5a24-a4e7-bb68a9efb4c9
-- title:
--   Hecke Ul Semisimple On LOld Space
-- statement:
--   Definitions and structural lemmas for Hecke Ul Semisimple On LOld Space, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeUlSemisimpleOnLOldSpace.lean

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_4d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTqSemisimpleCuspFormsGamma1Statement
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_f0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit
import Definitions.hex_dd.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitCuspFormStatement
import Definitions.hex_8a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamondStatement
import Definitions.hex_f0.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_FinDim
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv


set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
namespace GlobalTheory.OldSpace
theorem det_toGL (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det ≠ 0) :
    ((toGL A).det : ℝ) = (A.det : ℝ) := by
  unfold toGL
  rw [dif_neg hA]
  simp [Matrix.det_fin_two]
theorem sigma_toGL (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : 0 < A.det) (c : ℂ) : σ (toGL A) c = c := by
  have h : (0 : ℝ) < ((toGL A).det : ℝ) := by
    rw [det_toGL A hA.ne']; exact_mod_cast hA
  have h' : 0 < (↑(toGL A) : Matrix (Fin 2) (Fin 2) ℝ).det := by simpa using h
  simp [UpperHalfPlane.σ, h']
theorem slash_smul_toGL (k : ℤ) (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : 0 < A.det) (c : ℂ) (f : ℍ → ℂ) :
    (c • f) ∣[k] toGL A = c • (f ∣[k] toGL A) := by
  rw [ModularForm.smul_slash, sigma_toGL A hA]
end GlobalTheory.OldSpace
namespace GlobalTheory.OldSpace
end GlobalTheory.OldSpace
namespace GlobalTheory.OldSpace
theorem det_dg (l : ℕ) : (dg (l : ℤ) 1).det = l := by simp [dg, Matrix.det_fin_two_of]
theorem det_ulFam (l : ℕ) (j : Fin l) : (ulFam l j).det = l := by simp [ulFam, Matrix.det_fin_two_of]
noncomputable def uL (k : ℤ) (l : ℕ) : Module.End ℂ (ℍ → ℂ) where
  toFun := UlF k l
  map_add' f g := by
    unfold UlF hkF
    simp [SlashAction.add_slash, Finset.sum_add_distrib]
  map_smul' c f := by
    unfold UlF hkF
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hl : l = 0
    · subst hl; exact j.elim0
    exact slash_smul_toGL k _ (by rw [det_ulFam]; exact_mod_cast Nat.pos_of_ne_zero hl) c f
noncomputable def vL (k : ℤ) (l : ℕ) (hl : 0 < l) : Module.End ℂ (ℍ → ℂ) where
  toFun f := f ∣[k] toGL (dg l 1)
  map_add' f g := SlashAction.add_slash _ _ _ _
  map_smul' c f := slash_smul_toGL k _ (by rw [det_dg]; exact_mod_cast hl) c f
end GlobalTheory.OldSpace
namespace GlobalTheory.OldSpace
def HasChi (N : ℕ) (k : ℤ) (χ : DirichletCharacter ℂ N) (f : ℍ → ℂ) : Prop :=
  ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 N → f ∣[k] γ = χ ((mat γ 1 1 : ℤ) : ZMod N) • f
theorem hasChi_zero (N : ℕ) (k : ℤ) (χ : DirichletCharacter ℂ N) : HasChi N k χ 0 := by
  intro γ _; simp
theorem hasChi_add {N : ℕ} {k : ℤ} {χ : DirichletCharacter ℂ N} {f g : ℍ → ℂ} (hf : HasChi N k χ f)
    (hg : HasChi N k χ g) : HasChi N k χ (f + g) := by
  intro γ hγ; rw [SlashAction.add_slash, hf γ hγ, hg γ hγ, smul_add]
theorem hasChi_smul {N : ℕ} {k : ℤ} {χ : DirichletCharacter ℂ N} {f : ℍ → ℂ} (c : ℂ) (hf : HasChi N k χ f) :
    HasChi N k χ (c • f) := by
  intro γ hγ; rw [ModularForm.SL_smul_slash, hf γ hγ, smul_comm]
noncomputable def coeL (N : ℕ) (k : ℤ) : CuspForm (CongruenceSubgroup.Gamma1 N) k →ₗ[ℂ] (ℍ → ℂ) where
  toFun f := ⇑f
  map_add' f g := rfl
  map_smul' c f := rfl
def chiSpace (N : ℕ) (k : ℤ) (χ : DirichletCharacter ℂ N) : Submodule ℂ (ℍ → ℂ) where
  carrier := {G | ∃ f : CuspForm (CongruenceSubgroup.Gamma1 N) k, ⇑f = G ∧ HasChi N k χ G}
  add_mem' := by
    rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    exact ⟨f + g, rfl, hasChi_add hf hg⟩
  zero_mem' := ⟨0, rfl, hasChi_zero N k χ⟩
  smul_mem' := by
    rintro c _ ⟨f, rfl, hf⟩
    exact ⟨c • f, rfl, hasChi_smul c hf⟩
def Good (u : Module.End ℂ (ℍ → ℂ)) (α : ℂ) (G : ℍ → ℂ) : Prop :=
  ∃ g : ℂ[X], g.eval α ≠ 0 ∧ aeval u ((X - C α) * g) G = 0
end GlobalTheory.OldSpace
namespace GlobalTheory.OldSpace
end GlobalTheory.OldSpace
namespace GlobalTheory.OldSpace
end GlobalTheory.OldSpace


