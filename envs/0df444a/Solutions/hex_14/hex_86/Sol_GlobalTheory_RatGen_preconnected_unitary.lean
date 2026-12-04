-- Prove2me | solution 1 for GlobalTheory.RatGen.preconnected_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:30:07.946936+00:00
-- url     : https://prove2.me/submissions/a7a92719-f7e9-4ab1-825f-8dca366bf1b6

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_a2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RealAdelesCmFieldEquivComplexCmType
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_1b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointsGenerate
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_a2.hex_b3.Thm_GlobalTheory_CayleyInv_cayley_transform
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e1.hex_f5.Thm_GlobalTheory_Mass_OnePlace_unitary_transpose
import Theorems.hex_87.hex_91.Thm_GlobalTheory_NormOneInfinite_normOne_infinite
import Theorems.hex_d7.hex_73.Thm_GlobalTheory_NormSum_RepAt_exists_unit_det
import Theorems.hex_cf.hex_84.Thm_GlobalTheory_NormSum_RepAt_normOne_infinite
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
import Theorems.hex_9d.hex_03.Thm_P2M_GlobalTheory_UnRep_WeakApprox_map_smul___9facef897ec7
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open GlobalTheory GlobalTheory.RatGen
open scoped TensorProduct Matrix ComplexOrder
open Formalism.UG GlobalTheory.UnRep.WeakApprox
namespace GlobalTheory.RatGen
theorem _root_.solution {K R A : Type} [Field K] [CharZero K] [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [IsArtinianRing R] (ι : K →+* R) (c : K →+* K) (σ : R →+* R)
    (hσι : ∀ x, σ (ι x) = ι (c x)) (hc : ∀ x, c (c x) = x) (hne : ∃ z, c z ≠ z) (hσ : ∀ x, σ (σ x) = x)
    (h2 : ∀ x : R, IsUnit x → ContinuousAt Ring.inverse x)
    [TopologicalSpace A] [PreconnectedSpace A] (p : A → R) (hp : Continuous p) (hpσ : ∀ a, σ (p a) = p a)
    (a₀ a₁ : A) (h₀ : p a₀ = 0) (h₁ : p a₁ = 1) {n : ℕ}
    (J : Matrix (Fin n) (Fin n) R) (hJ : cT σ J = J) (hdet : IsUnit J.det)
    (hdef : ∀ S : Matrix (Fin n) (Fin n) R, Sᵀ * Jᵀ + Jᵀ * S.map σ = 0 → IsUnit (1 + S).det) :
    PreconnectedSpace (UJ σ J) := by
  have he : Topology.IsEmbedding (Units.val : GL (Fin n) R → Matrix (Fin n) (Fin n) R) :=
    Units.isEmbedding_val_mk' (f := Inv.inv)
      (fun M hM => (continuousAt_matrix_inv M (h2 _ ((Matrix.isUnit_iff_isUnit_det _).1 hM))).continuousWithinAt)
      (fun u => (Matrix.coe_units_inv u).symm)
  have he' : Topology.IsInducing (fun h : UJ σ J => h.1.1) :=
    he.isInducing.comp Topology.IsInducing.subtypeVal
  have h2' : IsUnit (2 : R) := by
    have := (two_ne_zero (α := K)).isUnit.map ι
    rwa [map_ofNat] at this
  have hdet' : IsUnit (Jᵀ).det := by rwa [Matrix.det_transpose]
  obtain ⟨c1, c2, c3, -⟩ := GlobalTheory.CayleyInv.cayley_transform R σ n Jᵀ hσ
    (by rw [Matrix.transpose_map]; exact congrArg Matrix.transpose hJ) hdet' h2'
  have mk : ∀ M : Matrix (Fin n) (Fin n) R, Mᵀ * Jᵀ * M.map σ = Jᵀ → ∃ u : UJ σ J, u.1.1 = M := by
    intro M hM
    have hu : IsUnit M.det := by
      have := hdet'
      rw [← hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose M] at this
      exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left this)
    obtain ⟨u, rfl⟩ := (Matrix.isUnit_iff_isUnit_det _).2 hu
    exact ⟨⟨u, (GlobalTheory.Mass.OnePlace.unitary_transpose _ _ _).2 hM⟩, rfl⟩
  have step : ∀ k : UJ σ J, IsUnit (1 + k.1.1).det → k ∈ Subgroup.connectedComponentOfOne (UJ σ J) := by
    intro k hk
    obtain ⟨hS, -⟩ := c1 k.1.1 ((GlobalTheory.Mass.OnePlace.unitary_transpose _ _ _).1 k.2) hk
    have hkS := c2 k.1.1 hk
    set S : Matrix (Fin n) (Fin n) R := (1 - k.1.1) * (1 + k.1.1)⁻¹
    have hsk : ∀ a, (p a • S)ᵀ * Jᵀ + Jᵀ * (p a • S).map σ = 0 := fun a => by
      rw [map_smul'', hpσ, Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hS, smul_zero]
    choose f hf using fun a => mk _ (c3 _ (hsk a) (hdef _ (hsk a)))
    have hT : Continuous fun a => p a • S := hp.smul continuous_const
    have hfc : Continuous f := by
      rw [he'.continuous_iff]
      have : ((fun h : UJ σ J => h.1.1) ∘ f) = fun a => (1 - p a • S) * (1 + p a • S)⁻¹ := funext hf
      rw [this]
      refine (continuous_const.sub hT).mul (continuous_iff_continuousAt.2 fun a => ?_)
      exact ContinuousAt.comp (f := fun a => 1 + p a • S)
        (continuousAt_matrix_inv _ (h2 _ (hdef _ (hsk a)))) (continuous_const.add hT).continuousAt
    have e0 : f a₀ = 1 := Subtype.ext (Units.ext (by rw [hf, h₀]; simp))
    have e1 : f a₁ = k := Subtype.ext (Units.ext (by rw [hf, h₁, one_smul, hkS]))
    exact (isPreconnected_range hfc).subset_connectedComponent ⟨a₀, e0⟩ ⟨a₁, e1⟩
  have all : ∀ g : UJ σ J, g ∈ Subgroup.connectedComponentOfOne (UJ σ J) := by
    intro g
    obtain ⟨lam, ⟨hlam, hl1⟩, hu⟩ := GlobalTheory.NormSum.RepAt.exists_unit_det ι g.1.1 _
      (GlobalTheory.NormSum.RepAt.normOne_infinite c hc hne)
    have hl : ι lam * σ (ι lam) = 1 := by rw [hσι, ← map_mul, hlam, map_one]
    obtain ⟨s, hs⟩ := mk (ι lam • 1) (by
      rw [map_smul'', Matrix.transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hl,
        one_smul, Matrix.map_one _ (map_zero σ) (map_one σ), Matrix.transpose_one, one_mul, mul_one])
    have m1 := step s (by
      have : (1 : Matrix (Fin n) (Fin n) R) + ι lam • 1 = ι (1 + lam) • 1 := by
        rw [map_add, map_one, add_smul, one_smul]
      rw [hs, this, Matrix.det_smul, Matrix.det_one, mul_one]
      exact (hl1.isUnit.map ι).pow _)
    have m2 := step (s * g) (by
      have : (s * g).1.1 = s.1.1 * g.1.1 := rfl
      rw [this, hs, smul_mul_assoc, one_mul]
      exact hu)
    simpa using mul_mem (inv_mem m1) m2
  refine ⟨?_⟩
  have : connectedComponent (1 : UJ σ J) = Set.univ := Set.eq_univ_of_forall all
  rw [← this]
  exact isPreconnected_connectedComponent
end GlobalTheory.RatGen
