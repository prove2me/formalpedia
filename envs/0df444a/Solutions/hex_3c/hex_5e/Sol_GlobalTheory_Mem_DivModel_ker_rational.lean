-- Prove2me | solution 1 for GlobalTheory.Mem.DivModel.ker_rational
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:47:13.762568+00:00
-- url     : https://prove2.me/submissions/76a52c4f-7c6e-441c-b8c4-2080c6ce5794

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_8c.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsDivStage
import Theorems.hex_67.hex_3b.Thm_GlobalTheory_Mem_DivModel_ext_one_tmul
import Theorems.hex_51.hex_ad.Thm_GlobalTheory_Mem_DivModel_ext_inj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DivModel
open Formalism.BasicNotions NumberField IsDedekindDomain TensorProduct
variable {K : Type} [Field K] {V M ι : Type} [AddCommGroup V] [Module K V] [AddCommGroup M] [Module ℂ M]
namespace GlobalTheory.Mem.DivModel
theorem _root_.solution [Fintype ι] {J : Type} [Fintype J] (σ : K →+* ℂ) (e : V →ₛₗ[σ] M)
    (b : Module.Basis ι K V) (h : LinearIndependent ℂ (fun a => e (b a))) (N : J → M →ₗ[ℂ] M)
    (n : J → V →ₗ[K] V) (hn : ∀ j x, e (n j x) = N j (e x)) (φ : M)
    (hφ : φ ∈ Submodule.span ℂ (Set.range (fun a => e (b a)))) (h0 : ∀ j, N j φ = 0) :
    φ ∈ Submodule.span ℂ (e '' {x | ∀ j, n j x = 0}) := by
  classical
  letI := σ.toAlgebra
  obtain ⟨t, rfl⟩ : φ ∈ LinearMap.range (ext σ e b) := by
    rw [ext, Module.Basis.constr_range]; exact hφ
  have hc : ∀ j t, ext σ e b ((n j).baseChange ℂ t) = N j (ext σ e b t) := by
    intro j t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c x =>
      have : ∀ y : V, c ⊗ₜ[K] y = c • ((1 : ℂ) ⊗ₜ[K] y) := fun y => by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [LinearMap.baseChange_tmul, this, this, map_smul, map_smul, map_smul, ext_one_tmul, ext_one_tmul, hn]
  have ht : ∀ j, (n j).baseChange ℂ t = 0 := fun j =>
    ext_inj σ e b h (by rw [hc, h0, map_zero])
  set P : V →ₗ[K] (J → V) := LinearMap.pi n with hP
  obtain ⟨g, hg⟩ : ∃ g : (J → V) →ₗ[K] V, P ∘ₗ g ∘ₗ P = P := by
    obtain ⟨s, hs⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
    obtain ⟨g, hg⟩ := LinearMap.exists_extend s
    refine ⟨g, LinearMap.ext fun x => ?_⟩
    have h1 : g (P x) = s (P.rangeRestrict x) := by rw [← hg]; rfl
    have h2 := LinearMap.congr_fun hs (P.rangeRestrict x)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h2 ⊢
    rw [h1]
    exact congrArg Subtype.val h2
  have hsum : g ∘ₗ P = ∑ j, (g ∘ₗ LinearMap.single K (fun _ => V) j) ∘ₗ n j := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, ← map_sum]
    congr 1
    ext j
    simp [hP, Finset.sum_apply, Pi.single_apply]
  have hz : (g ∘ₗ P).baseChange ℂ t = 0 := by
    rw [hsum, ← LinearMap.baseChangeHom_apply, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [LinearMap.baseChangeHom_apply, LinearMap.baseChange_comp, LinearMap.comp_apply, ht, map_zero]
  have ht' : t = (LinearMap.id - g ∘ₗ P).baseChange ℂ t := by
    rw [LinearMap.baseChange_sub, LinearMap.sub_apply, hz]; simp
  rw [ht']
  generalize t = s
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
  | tmul c x =>
    have : ∀ y : V, c ⊗ₜ[K] y = c • ((1 : ℂ) ⊗ₜ[K] y) := fun y => by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [LinearMap.baseChange_tmul, this, map_smul, ext_one_tmul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun j => ?_, rfl⟩)
    have h3 := congrFun (LinearMap.congr_fun hg x) j
    simp only [LinearMap.comp_apply, hP, LinearMap.pi_apply] at h3
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub, hP, h3, sub_self]
end GlobalTheory.Mem.DivModel
