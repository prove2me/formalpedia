-- Prove2me | solution 1 for GlobalTheory.RealApprox.dense_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:41:51.950067+00:00
-- url     : https://prove2.me/submissions/c1580922-affc-4d55-a75c-1bc90896d03a

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_f1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryTranspose
import Definitions.hex_dc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicSplit
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Theorems.hex_84.hex_f4.Thm_GlobalTheory_RealApprox_mem_closure_unitary
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open GlobalTheory GlobalTheory.RealApprox
open scoped TensorProduct Matrix
open Formalism.UG
namespace GlobalTheory.RealApprox
theorem _root_.solution {K R : Type} [Field K] [CharZero K] [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [IsArtinianRing R] [Nontrivial R] (ι : K →+* R) (c : K →+* K) (σ : R →+* R)
    (hσι : ∀ x, σ (ι x) = ι (c x)) (hc : ∀ x, c (c x) = x) (hne : ∃ z, c z ≠ z) (hσ : ∀ x, σ (σ x) = x)
    (hσc : Continuous σ) (hd : DenseRange ι) (h1 : IsOpen {x : R | IsUnit x})
    (h2 : ∀ x : R, IsUnit x → ContinuousAt Ring.inverse x) {n : ℕ}
    (J : Matrix (Fin n) (Fin n) K) (hJ : cT c J = J) (hdet : J.det ≠ 0) :
    Dense {h : UJ σ (J.map ι) | h.1 ∈ (UJ c J).map (bc ι)} := by
  have hJu : IsUnit J.det := isUnit_iff_ne_zero.2 hdet
  have hcT : ∀ {A : Type} [CommRing A] (τ : A →+* A) (M : Matrix (Fin n) (Fin n) A), cT τ M = (M.map τ)ᵀ :=
    fun _ _ => rfl
  have hJ2 : (J.map c)ᵀ = J := by rw [← hcT]; exact hJ
  have hJ'u : IsUnit (J.map ι).det := by
    have e : (J.map ι).det = ι J.det := (RingHom.map_det ι J).symm
    rw [e]; exact hJu.map ι
  have hmapc : ∀ M : Matrix (Fin n) (Fin n) K, (M.map ι).map σ = (M.map c).map ι := by
    intro M; ext i j; simp [hσι]
  have hinv : ∀ u : GL (Fin n) R, cT σ (u : Matrix (Fin n) (Fin n) R) * J.map ι * u = J.map ι →
      ((u⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = (J.map ι)⁻¹ * ((u : Matrix (Fin n) (Fin n) R).map σ)ᵀ * J.map ι := by
    intro u hu
    apply Units.inv_eq_of_mul_eq_one_left
    rw [← hcT]
    calc (J.map ι)⁻¹ * cT σ (u : Matrix (Fin n) (Fin n) R) * J.map ι * u
        = (J.map ι)⁻¹ * (cT σ (u : Matrix (Fin n) (Fin n) R) * J.map ι * u) := by simp only [mul_assoc]
      _ = 1 := by rw [hu, Matrix.nonsing_inv_mul _ hJ'u]
  let F : Matrix (Fin n) (Fin n) R → Matrix (Fin n) (Fin n) R × (Matrix (Fin n) (Fin n) R)ᵐᵒᵖ :=
    fun M => (M, MulOpposite.op ((J.map ι)⁻¹ * (M.map σ)ᵀ * J.map ι))
  have hFc : Continuous F := continuous_id.prodMk (MulOpposite.continuous_op.comp
    ((continuous_const.matrix_mul (continuous_id.matrix_map hσc).matrix_transpose).matrix_mul continuous_const))
  let ψ : UJ σ (J.map ι) → Matrix (Fin n) (Fin n) R × (Matrix (Fin n) (Fin n) R)ᵐᵒᵖ :=
    fun x => Units.embedProduct _ x.1
  have hψ : Topology.IsInducing ψ :=
    Units.isEmbedding_embedProduct.isInducing.comp Topology.IsInducing.subtypeVal
  have hψF : ∀ x : UJ σ (J.map ι), ψ x = F ((x.1 : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) := by
    intro x
    have hx : cT σ ((x.1 : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * J.map ι * x.1 = J.map ι := x.2
    show ((x.1 : Matrix (Fin n) (Fin n) R), MulOpposite.op ((x.1⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)) =
      ((x.1 : Matrix (Fin n) (Fin n) R), MulOpposite.op ((J.map ι)⁻¹ * ((x.1 : Matrix (Fin n) (Fin n) R).map σ)ᵀ * J.map ι))
    rw [hinv x.1 hx]
  rw [hψ.dense_iff]
  intro x
  rw [hψF]
  have hx : cT σ ((x.1 : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * J.map ι * x.1 = J.map ι := x.2
  rw [hcT] at hx
  have eT : (Jᵀ).map ι = (J.map ι)ᵀ := Matrix.transpose_map
  have hg : ((x.1 : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)ᵀ * (Jᵀ).map ι *
      ((x.1 : GL (Fin n) R) : Matrix (Fin n) (Fin n) R).map σ = (Jᵀ).map ι := by
    have := congrArg Matrix.transpose hx
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose] at this
    rw [eT]; simpa only [mul_assoc] using this
  have hG : ((Jᵀ).map c)ᵀ = Jᵀ := by rw [Matrix.transpose_map, hJ2]
  have hdetT : (Jᵀ).det ≠ 0 := by rwa [Matrix.det_transpose]
  have hcl := mem_closure_unitary ι c σ hσι hc hne hσ hσc hd h1 h2 Jᵀ hG hdetT _ hg
  refine closure_mono ?_ (mem_closure_image hFc.continuousAt hcl)
  rintro _ ⟨m, ⟨γ, hγ, rfl⟩, rfl⟩
  have hγ' : cT c γ * J * γ = J := by
    rw [hcT]
    have := congrArg Matrix.transpose hγ
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose] at this
    simpa only [mul_assoc] using this
  have hγl : (J⁻¹ * cT c γ * J) * γ = 1 := by
    calc (J⁻¹ * cT c γ * J) * γ = J⁻¹ * (cT c γ * J * γ) := by simp only [mul_assoc]
      _ = 1 := by rw [hγ', Matrix.nonsing_inv_mul _ hJu]
  let γu : GL (Fin n) K := ⟨γ, J⁻¹ * cT c γ * J, mul_eq_one_comm.1 hγl, hγl⟩
  have hγmem : γu ∈ UJ c J := hγ'
  have hv : ((bc ι γu : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = γ.map ι := rfl
  have hbmem : bc ι γu ∈ UJ σ (J.map ι) := by
    show cT σ ((bc ι γu : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * J.map ι * (bc ι γu : GL (Fin n) R) = J.map ι
    rw [hv, hcT, hmapc, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← hcT, hγ']
  refine ⟨⟨bc ι γu, hbmem⟩, Subgroup.mem_map_of_mem _ hγmem, ?_⟩
  rw [hψF]
  rfl
end GlobalTheory.RealApprox
