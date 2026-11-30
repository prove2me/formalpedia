-- Prove2me | solution 1 for Formalism.MainNotions.N.JsetEmb.finrank_sum_embedding_eigenspaces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T09:45:31.761519+00:00
-- url     : https://prove2.me/submissions/1371af2f-8729-439c-bd26-e8f74aecc059

import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ee.hex_85.Def_Lemmata_GeneralBFactUpperForm_Imports
import Definitions.hex_4a.hex_75.Def_Lemmata_GeneralBFactUpperVariant_Imports
import Definitions.hex_5e.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JsetEmb
import Theorems.hex_20.hex_48.Thm_Formalism_MainNotions_N_JsetEmb_nodal_dvd_of_roots
import Theorems.hex_49.hex_35.Thm_Formalism_MainNotions_N_JsetEmb_aeval_mem_stable_submodule
import Theorems.hex_13.hex_21.Thm_Formalism_MainNotions_N_JsetEmb_aeval_apply_eigenvector_alt
import Theorems.hex_4c.hex_33.Thm_Formalism_MainNotions_N_JsetEmb_aeval_map_commute
import Theorems.hex_d4.hex_29.Thm_Formalism_MainNotions_N_JsetEmb_lagrange_eigen_decomposition
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.JsetEmb
open Formalism.WeaklyAdmissibleFiltrations Module Polynomial TensorProduct
variable {Qp K LL M : Type*} [Field Qp] [Field K] [Field LL] [Algebra Qp K] [Algebra Qp LL]
  [AddCommGroup M] [Module LL M]
namespace Formalism.MainNotions.N.JsetEmb
theorem _root_.solution [FiniteDimensional Qp K] [Algebra.IsSeparable Qp K] [Fintype (K →ₐ[Qp] LL)]
    (hcard : Fintype.card (K →ₐ[Qp] LL) = finrank Qp K)
    (m : K →+* Module.End LL M)
    (hm : ∀ q, m (algebraMap Qp K q) = algebraMap LL _ (algebraMap Qp LL q))
    (W : Submodule LL M) [FiniteDimensional LL W] (hW : ∀ c x, x ∈ W → m c x ∈ W) :
    finrank LL W = ∑ τ : K →ₐ[Qp] LL,
      finrank LL ↥(W ⊓ ⨅ c : K, LinearMap.ker ((m c : M →ₗ[LL] M) - τ c • LinearMap.id)) := by
  classical
  have pb : PowerBasis Qp K := Field.powerBasisOfFiniteOfSeparable Qp K
  have hU : ∀ (τ : K →ₐ[Qp] LL) (u : M),
      u ∈ (⨅ c : K, LinearMap.ker ((m c : M →ₗ[LL] M) - τ c • LinearMap.id)) ↔
        ∀ c, m c u = τ c • u := by
    intro τ u
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero]
  have hv : Function.Injective fun τ : K →ₐ[Qp] LL => τ pb.gen := fun τ σ h => pb.algHom_ext h
  have hint : IsIntegral Qp pb.gen := Algebra.IsIntegral.isIntegral _
  have hroot : ∀ τ : K →ₐ[Qp] LL,
      ((minpoly Qp pb.gen).map (algebraMap Qp LL)).eval (τ pb.gen) = 0 := by
    intro τ
    rw [eval_map, ← aeval_def, aeval_algHom_apply, minpoly.aeval, map_zero]
  have hnf : (minpoly Qp pb.gen).map (algebraMap Qp LL) =
      Lagrange.nodal Finset.univ fun τ : K →ₐ[Qp] LL => τ pb.gen := by
    refine eq_of_monic_of_dvd_of_natDegree_le Lagrange.nodal_monic ((minpoly.monic hint).map _)
      (nodal_dvd_of_roots hv hroot) ?_
    rw [natDegree_map, pb.natDegree_minpoly, ← pb.finrank, ← hcard, Lagrange.natDegree_nodal,
      Finset.card_univ]
  have hT0 : aeval (m pb.gen) (Lagrange.nodal Finset.univ fun τ : K →ₐ[Qp] LL => τ pb.gen) = 0 := by
    rw [← hnf, aeval_map_commute m hm, minpoly.aeval, map_zero]
  have : Nonempty (K →ₐ[Qp] LL) :=
    Fintype.card_pos_iff.1 (hcard ▸ Module.finrank_pos)
  obtain ⟨heig, hsum, hsel⟩ := lagrange_eigen_decomposition hv (m pb.gen) hT0

  have hall : ∀ (τ : K →ₐ[Qp] LL) (u : M), m pb.gen u = τ pb.gen • u → ∀ c, m c u = τ c • u := by
    intro τ u hu c
    obtain ⟨g, -, rfl⟩ := pb.exists_eq_aeval c
    rw [← aeval_map_commute m hm, aeval_apply_eigenvector_alt _ _ u hu, eval_map, ← aeval_def,
      aeval_algHom_apply]
  set e : (K →ₐ[Qp] LL) → Module.End LL M := fun τ =>
    aeval (m pb.gen) (Lagrange.basis Finset.univ (fun σ : K →ₐ[Qp] LL => σ pb.gen) τ) with he
  have heW : ∀ τ x, x ∈ W → e τ x ∈ W := fun τ x hx =>
    aeval_mem_stable_submodule _ W (fun y hy => hW pb.gen y hy) _ x hx
  have heU : ∀ τ x, e τ x ∈ (⨅ c : K, LinearMap.ker ((m c : M →ₗ[LL] M) - τ c • LinearMap.id)) :=
    fun τ x => (hU τ _).2 (hall τ _ (heig τ x))
  have hsel' : ∀ σ τ u, u ∈ (⨅ c : K, LinearMap.ker ((m c : M →ₗ[LL] M) - τ c • LinearMap.id)) →
      e σ u = if σ = τ then u else 0 := fun σ τ u hu => hsel σ τ u ((hU τ u).1 hu pb.gen)
  let Φ : W ≃ₗ[LL] ((τ : K →ₐ[Qp] LL) →
      ↥(W ⊓ ⨅ c : K, LinearMap.ker ((m c : M →ₗ[LL] M) - τ c • LinearMap.id))) :=
    { toFun := fun w τ => ⟨e τ w, Submodule.mem_inf.2 ⟨heW τ w w.2, heU τ w⟩⟩
      map_add' := fun x y => by
        funext τ; apply Subtype.ext
        show e τ (x + y : M) = e τ x + e τ y
        rw [map_add]
      map_smul' := fun a x => by
        funext τ; apply Subtype.ext
        show e τ (a • (x : M)) = a • e τ x
        rw [map_smul]
      invFun := fun F => ⟨∑ τ, (F τ : M), W.sum_mem fun τ _ => (Submodule.mem_inf.1 (F τ).2).1⟩
      left_inv := fun w => by
        apply Subtype.ext
        show ∑ τ, e τ w = w
        exact hsum w
      right_inv := fun F => by
        funext σ; apply Subtype.ext
        show e σ (∑ τ, (F τ : M)) = F σ
        rw [map_sum, Finset.sum_congr rfl fun τ _ => hsel' σ τ _ (Submodule.mem_inf.1 (F τ).2).2]
        simp }
  rw [Φ.finrank_eq, Module.finrank_pi_fintype]
end Formalism.MainNotions.N.JsetEmb
