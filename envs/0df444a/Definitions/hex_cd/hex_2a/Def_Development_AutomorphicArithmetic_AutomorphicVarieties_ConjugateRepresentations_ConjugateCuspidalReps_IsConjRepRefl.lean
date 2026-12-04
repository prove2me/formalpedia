-- Prove2me | Definitions.hex_cd.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_ConjugateCuspidalReps_IsConjRepRefl
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_ConjugateCuspidalReps_IsConjRepRefl
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T13:52:37.437837+00:00
-- url     : https://prove2.me/theorems/cd2af025-9b61-5b66-822e-e907284468c4
-- title:
--   Is Conj Rep Refl
-- statement:
--   Definitions and structural lemmas for Is Conj Rep Refl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConjugateRepresentations/ConjugateCuspidalReps/IsConjRepRefl.lean

import Mathlib
import Definitions.hex_33.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HasCohomology
import Definitions.hex_8a.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_DerivativeRightTranslateL2
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af
namespace UpperTheory.V.Cj.R
def IsRegInt (a : ℕ) (m : Multiset ℂ) : Prop :=
  Multiset.card m = a ∧ m.Nodup ∧ ∀ z ∈ m, ∃ n : ℤ, z = (n : ℂ) + ((a : ℂ) - 1) / 2
def IsConjRep {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ} (σ : ℂ ≃+* ℂ) (Ξ Ξ' : AlgRep E a) : Prop :=
  ∃ h : Ξ.d = Ξ'.d, ∀ γ i j, ratC Ξ' γ (Fin.cast h i) (Fin.cast h j) = σ (ratC Ξ γ i j)
def ExAlgRep : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (m : (E →+* ℂ) → Multiset ℂ),
    (∀ τ, IsRegInt a (m τ)) → ∃ Ξ : AlgRep E a, ∀ τ, AlgInfChar Ξ τ ((m τ).map Neg.neg)
def ExAlgRepCusp : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (π : CuspSub E a), (CG.mk π).IsRegAlg →
    ∃ Ξ : AlgRep E a, ∀ τ, ∃ m, π.HasInfChar τ m ∧ AlgInfChar Ξ τ (m.map Neg.neg)
def ConjAlgMat : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (Ξ : AlgRep E a) (σ : ℂ ≃+* ℂ),
    ∃ (M : GL (Fin a) (Cinf E) →* Matrix (Fin Ξ.d) (Fin Ξ.d) ℂ) (hr : ∀ i j, (fun y => M y i j) ∈ regFun E a)
      (hi : ∀ W : Submodule ℂ (Fin Ξ.d → ℂ), (∀ y, ∀ v ∈ W, M y *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤),
      (∀ γ, ratC ⟨Ξ.d, M, hr, Ξ.pos, hi⟩ γ = (ratC Ξ γ).map σ) ∧
        ∀ τ m, AlgInfChar Ξ τ m → AlgInfChar ⟨Ξ.d, M, hr, Ξ.pos, hi⟩ (σ.toRingHom.comp τ) m
def ConjAlgRep : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (Ξ : AlgRep E a) (σ : ℂ ≃+* ℂ),
    ∃ Ξ' : AlgRep E a, IsConjRep σ Ξ Ξ' ∧ ∀ τ m, AlgInfChar Ξ τ m → AlgInfChar Ξ' (σ.toRingHom.comp τ) m
end UpperTheory.V.Cj.R


