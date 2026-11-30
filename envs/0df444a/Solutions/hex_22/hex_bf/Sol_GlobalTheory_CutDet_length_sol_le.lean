-- Prove2me | solution 1 for GlobalTheory.CutDet.length_sol_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:19:06.850367+00:00
-- url     : https://prove2.me/submissions/930647f1-cdbb-4543-904b-06eba71bdef8

import Mathlib
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_eb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CMemCoeffSub
import Definitions.hex_9a.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeterminantLemmaDiscreteValuationRingQuotientLenStatement
import Definitions.hex_f7.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CutValueMemHeckeValueIdealOffSupportStatement
import Definitions.hex_63.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmer
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthHeckeQuotientLeCocycleSpanDeterminant
import Theorems.hex_da.hex_dd.Thm_GlobalTheory_CutDet_baer_KOG
import Theorems.hex_12.hex_39.Thm_GlobalTheory_CutDet_exists_ext
import Theorems.hex_96.hex_08.Thm_GlobalTheory_CutDet_matHom_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
noncomputable section
open GlobalTheory GlobalTheory.CutDet
open scoped Kronecker
variable {O : Type} [CommRing O] [IsDomain O]
namespace GlobalTheory.CutDet
theorem _root_.solution [IsPrincipalIdealRing O] {M Γ : Type} [Ring M] [Algebra O M] (A : Subalgebra O M)
    {d g : ℕ} (ψ : A →ₐ[O] Matrix (Fin d) (Fin d) O) (ψ' : M → Matrix (Fin d) (Fin d) O)
    (hψ : ∀ a : A, ψ a = ψ' a) (y : Γ → M) (γ : Fin g → Γ) (Y Z : M → Prop)
    (hY : ∀ m, Y m → ∃ θ : Fin g → A, m = ∑ q, (θ q : M) * y (γ q))
    (Rel : Submodule A (Fin g → A)) (hRel : ∀ θ : Fin g → A, Z (∑ q, (θ q : M) * y (γ q)) → θ ∈ Rel)
    (hZ : Z 0) :
    Module.length O ↥(⨅ θ ∈ Rel, LinearMap.ker (∑ q : Fin g, (matKO (ψ (θ q))).comp
      (LinearMap.proj q : (Fin g → KOG O d) →ₗ[O] KOG O d))) ≤
    Module.length O ↥(Submodule.span O {c : Γ → KOG O d | ∃ φ : M →ₗ[O] KOG O d,
      (∀ a, a ∈ A → ∀ m, Y m → φ (a * m) = matKO (ψ' a) (φ m)) ∧
      (∀ m, Y m → Z m → φ m = 0) ∧ c = fun s => φ (y s)}) := by
  classical
  set C := Submodule.span O {c : Γ → KOG O d | ∃ φ : M →ₗ[O] KOG O d,
      (∀ a, a ∈ A → ∀ m, Y m → φ (a * m) = matKO (ψ' a) (φ m)) ∧
      (∀ m, Y m → Z m → φ m = 0) ∧ c = fun s => φ (y s)} with hC
  have hle : (⨅ θ ∈ Rel, LinearMap.ker (∑ q : Fin g, (matKO (ψ (θ q))).comp
      (LinearMap.proj q : (Fin g → KOG O d) →ₗ[O] KOG O d))) ≤
      C.map (LinearMap.funLeft O (KOG O d) γ) := by
    intro w hw
    have hw' : ∀ θ ∈ Rel, ∑ q, matKO (ψ (θ q)) (w q) = 0 := by
      intro θ hθ
      have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hw θ) hθ
      simpa [LinearMap.sum_apply] using this
    let F : (Fin g → A) →ₗ[O] M := ∑ q, (LinearMap.mulRight O (y (γ q))).comp
      (A.val.toLinearMap.comp (LinearMap.proj q))
    let G : (Fin g → A) →ₗ[O] KOG O d := ∑ q, (LinearMap.applyₗ (w q)).comp
      ((matHom d).toLinearMap.comp (ψ.toLinearMap.comp (LinearMap.proj q)))
    have hF : ∀ θ, F θ = ∑ q, (θ q : M) * y (γ q) := fun θ => by
      simp [F, LinearMap.sum_apply]
    have hG : ∀ θ, G θ = ∑ q, matKO (ψ (θ q)) (w q) := fun θ => by
      simp [G, LinearMap.sum_apply, matHom_apply]
    obtain ⟨φ, hφ⟩ := exists_ext (baer_KOG d) F G (by
      intro θ hθ
      rw [LinearMap.mem_ker] at hθ ⊢
      rw [hG]
      refine hw' θ (hRel θ ?_)
      rw [← hF, hθ]
      exact hZ)
    refine ⟨fun s => φ (y s), Submodule.subset_span ⟨φ, ?_, ?_, rfl⟩, ?_⟩
    · intro a ha m hm
      obtain ⟨θ, rfl⟩ := hY m hm
      have h1 : a * ∑ q, (θ q : M) * y (γ q) = F (fun q => ⟨a, ha⟩ * θ q) := by
        rw [hF, Finset.mul_sum]
        simp [mul_assoc]
      rw [h1, ← hF, hφ, hφ, hG, hG, map_sum, ← hψ ⟨a, ha⟩]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_mul, ← matHom_apply, map_mul]
      rfl
    · intro m hm hz
      obtain ⟨θ, rfl⟩ := hY m hm
      rw [← hF, hφ, hG]
      exact hw' θ (hRel θ hz)
    · funext q
      have h1 : y (γ q) = F (Pi.single q 1) := by
        rw [hF, Finset.sum_eq_single q] <;> simp +contextual
      change φ (y (γ q)) = w q
      rw [h1, hφ, hG, Finset.sum_eq_single q]
      · rw [Pi.single_eq_same, map_one, ← matHom_apply, map_one]
        rfl
      · intro b _ hb
        rw [Pi.single_eq_of_ne hb, map_zero, ← matHom_apply, map_zero]
        rfl
      · simp
  refine (Module.length_le_of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective _)).trans ?_
  exact Module.length_le_of_surjective ((LinearMap.funLeft O (KOG O d) γ).submoduleMap C)
    (LinearMap.submoduleMap_surjective _ _)
end GlobalTheory.CutDet
