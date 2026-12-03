-- Prove2me | Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T06:50:12.274105+00:00
-- url     : https://prove2.me/theorems/0fccb151-b36f-588d-9ca6-2edf64b1e651
-- title:
--   T2 Space Adelic General Linear Group Number Field
-- statement:
--   Definitions and structural lemmas for T2 Space Adelic General Linear Group Number Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/T2SpaceAdelicGeneralLinearGroupNumberField.lean

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_f0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscreteTopologyRatN
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3a.hex_c1.Thm_GlobalTheory_AdeleDiscrete_exists_nhds_zero_principal_eq_zero
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_cf.hex_93.Thm_GlobalTheory_AdelicUnitaryTop_locallyCompact_adele
import Theorems.hex_67.hex_7f.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_adele
import Theorems.hex_be.hex_6e.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_adeleRing_numberField
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_7b.hex_e8.Thm_GlobalTheory_ConstNotCusp_discreteTopology_ratN
import Theorems.hex_73.hex_85.Thm_GlobalTheory_ConstNotCusp_exists_compact_ratN
import Theorems.hex_b4.hex_b1.Thm_GlobalTheory_ConstNotCusp_not_isCuspidal_oneFn
import Theorems.hex_e4.hex_51.Thm_GlobalTheory_CuspRep_ContAut_continuous_of_isOpen_stab
import Theorems.hex_42.hex_fe.Thm_GlobalTheory_CuspRep_det_map
import Theorems.hex_d3.hex_42.Thm_GlobalTheory_CuspRep_expU_add
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_fd.hex_8b.Thm_GlobalTheory_CuspRep_unip_add
import Theorems.hex_12.hex_c8.Thm_GlobalTheory_CuspRep_unip_algebraMap
import Theorems.hex_46.hex_32.Thm_GlobalTheory_IdeleCovolume_det_ratGL
import Theorems.hex_25.hex_eb.Thm_GlobalTheory_IdeleCovolume_det_splitCentre
import Theorems.hex_34.hex_3a.Thm_GlobalTheory_IdeleCovolume_exists_compact_latticeGL
import Theorems.hex_60.hex_d9.Thm_GlobalTheory_IdeleCovolume_exists_nhds_idele
import Theorems.hex_9f.hex_77.Thm_GlobalTheory_IdeleCovolume_one_lt_ideleNorm_eIdele
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ae.hex_b8.Thm_GlobalTheory_SplitWeil_t2Space
import Theorems.hex_4a.hex_c3.Thm_GlobalTheory_integrableOn_fundamentalDomain_of_cocompact
import Theorems.hex_c1.hex_55.Thm_GlobalTheory_measure_addFundamentalDomain_lt_top_of_cocompact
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.OpTrace GlobalTheory.IdeleCovolume GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele
namespace GlobalTheory.CuspRep.CuspidalL2GL
section Top
variable (E : Type) [Field E] [NumberField E] (a : ℕ)
scoped instance t2Space_GA : T2Space (GA E a) :=
  haveI := GlobalTheory.AdelicUnitaryTop.t2Space_adeleRing_numberField E
  Units.isEmbedding_embedProduct.t2Space
scoped instance locallyCompactSpace_GA : LocallyCompactSpace (GA E a) :=
  haveI := GlobalTheory.AdelicUnitaryTop.locallyCompact_adele E
  haveI := GlobalTheory.AdelicUnitaryTop.t2Space_adeleRing_numberField E
  haveI : LocallyCompactSpace (Matrix (Fin a) (Fin a) (Ad E)) :=
    inferInstanceAs (LocallyCompactSpace (Fin a → Fin a → Ad E))
  haveI : LocallyCompactSpace (Matrix (Fin a) (Fin a) (Ad E))ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
  Units.isClosedEmbedding_embedProduct.locallyCompactSpace
scoped instance secondCountableTopology_GA : SecondCountableTopology (GA E a) :=
  haveI := GlobalTheory.AdelicUnitaryTop.secondCountable_adele E
  haveI : SecondCountableTopology (Matrix (Fin a) (Fin a) (Ad E)) :=
    inferInstanceAs (SecondCountableTopology (Fin a → Fin a → Ad E))
  haveI : SecondCountableTopology (Matrix (Fin a) (Fin a) (Ad E))ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  Units.isEmbedding_embedProduct.secondCountableTopology
scoped instance measurableSpace_GA : MeasurableSpace (GA E a) := borel _
scoped instance borelSpace_GA : BorelSpace (GA E a) := ⟨rfl⟩
variable {E a} in

theorem continuous_unip {r : ℕ} : Continuous (unip : (BlockIx a r → Ad E) → GA E a) := by
  have h : Continuous (nilM : (BlockIx a r → Ad E) → Matrix (Fin a) (Fin a) (Ad E)) :=
    continuous_matrix fun i j => by
      simp only [nilM, Matrix.of_apply]
      split_ifs
      · exact continuous_apply _
      · exact continuous_const
  exact Units.continuous_iff.2 ⟨continuous_const.add h, continuous_const.sub h⟩
end Top
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
section Lattice
theorem splitCentre_eq_scalar (t : ℝ) : splitCentre E a t =
    GeneralLinearGroup.scalar (Fin a) (infId E (expU fun _ : InfinitePlace E => (t : ℂ))) := by
  ext i j
  change (1 : Matrix (Fin a) (Fin a) (Ad E)) i j - sInf E ((1 : Matrix (Fin a) (Fin a) (Cinf E)) i j) +
    sInf E (Matrix.scalar (Fin a) (_ : Cinf E) i j) = Matrix.scalar (Fin a) (1 - sInf E 1 + sInf E _) i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]
theorem splitCentre_comm (t : ℝ) (g : GA E a) : splitCentre E a t * g = g * splitCentre E a t := by
  rw [splitCentre_eq_scalar]
  exact Units.ext (Matrix.scalar_commute _ (fun _ => Commute.all _ _) g.val).eq
theorem splitCentre_add (s t : ℝ) : splitCentre E a (s + t) = splitCentre E a s * splitCentre E a t := by
  rw [splitCentre, splitCentre, splitCentre, ← map_mul, ← map_mul, ← expU_add]
  congr 3
  funext w
  simp
theorem splitCentre_zero : splitCentre E a 0 = 1 := by
  simpa using splitCentre_add (E := E) (a := a) 0 0
theorem splitCentre_intCast (n : ℤ) : splitCentre E a n = splitCentre E a 1 ^ n := by
  let f : Multiplicative ℝ →* GA E a :=
    ⟨⟨fun t => splitCentre E a t.toAdd, splitCentre_zero⟩, fun s t => splitCentre_add _ _⟩
  have := map_zpow f (Multiplicative.ofAdd 1) n
  simpa [f] using this
theorem det_splitCentre_one : GeneralLinearGroup.det (splitCentre E a 1) = eIdele E ^ a := by
  rw [splitCentre_eq_scalar]
  refine Units.ext ?_
  change (Matrix.scalar (Fin a) (eIdele E : Ad E)).det = _
  simp
theorem ratGL_mem_latticeGL (γ : GL (Fin a) E) : ratGL E a γ ∈ latticeGL E a := Subgroup.mem_sup_left ⟨γ, rfl⟩
theorem zpow_mem_latticeGL (n : ℤ) : splitCentre E a 1 ^ n ∈ latticeGL E a := Subgroup.mem_sup_right ⟨n, rfl⟩
theorem mem_latticeGL_iff {g : GA E a} :
    g ∈ latticeGL E a ↔ ∃ (γ : GL (Fin a) E) (n : ℤ), ratGL E a γ * splitCentre E a 1 ^ n = g := by
  refine ⟨fun h => ?_, by rintro ⟨γ, n, rfl⟩; exact mul_mem (ratGL_mem_latticeGL γ) (zpow_mem_latticeGL n)⟩
  have : (Subgroup.zpowers (splitCentre E a 1)).Normal := ⟨by
    rintro _ ⟨n, rfl⟩ x
    refine ⟨n, ?_⟩
    beta_reduce
    rw [← splitCentre_intCast, ← splitCentre_comm, mul_inv_cancel_right]⟩
  obtain ⟨_, ⟨γ, rfl⟩, _, ⟨n, rfl⟩, e⟩ := Subgroup.mem_sup_of_normal_right.1 h
  exact ⟨γ, n, e⟩
scoped instance discreteTopology_latticeGL : DiscreteTopology (latticeGL E a) := by
  obtain ⟨W, hW, h⟩ := exists_nhds_idele E
  obtain ⟨U, hU, h0⟩ := GlobalTheory.AdeleDiscrete.exists_nhds_zero_principal_eq_zero E
  refine discreteTopology_of_isOpen_singleton_one (isOpen_iff_mem_nhds.2 ?_)
  rintro _ rfl
  have h1 : ∀ᶠ γ : latticeGL E a in 𝓝 1, GeneralLinearGroup.det (γ : GA E a) ∈ W :=
    (GeneralLinearGroup.continuous_det.comp continuous_subtype_val).continuousAt.preimage_mem_nhds (by simpa using hW)
  have h2 : ∀ᶠ γ : latticeGL E a in 𝓝 1, ∀ i j, ((γ : GA E a).val - 1) i j ∈ U := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    have hc : Continuous fun γ : latticeGL E a => ((γ : GA E a).val - 1) i j :=
      ((Units.continuous_val.comp continuous_subtype_val).sub continuous_const).matrix_elem i j
    exact hc.continuousAt.preimage_mem_nhds (by simpa using hU)
  filter_upwards [h1, h2] with ⟨g, hg⟩ e1 e2
  obtain ⟨γ, n, rfl⟩ := mem_latticeGL_iff.1 hg
  have hd : GeneralLinearGroup.det (ratGL E a γ) = diag E (GeneralLinearGroup.det γ) :=
    Units.ext (by rw [ratGL, GlobalTheory.CuspRep.det_map]; rfl)
  rw [map_mul, map_zpow, hd, det_splitCentre_one, ← zpow_natCast, ← _root_.zpow_mul] at e1
  have h3 := congrArg (ideleNorm (E := E)) (h _ _ e1)
  rw [map_mul, map_zpow, map_one, show ideleNorm (E := E) (diag E _) = 1 from ideleNorm_principalIdele _, one_mul,
    zpow_eq_one_iff_right₀ (zero_lt_one.trans (one_lt_ideleNorm_eIdele E)).le (one_lt_ideleNorm_eIdele E).ne',
    mul_eq_zero] at h3
  refine Subtype.ext ?_
  rcases h3 with h3 | rfl
  · obtain rfl : a = 0 := by exact_mod_cast h3
    exact Subsingleton.elim _ _
  · simp only [zpow_zero, mul_one] at e2 ⊢
    have : γ = 1 := Units.ext (sub_eq_zero.1 (Matrix.ext fun i j => h0 _ (by
      convert e2 i j using 1
      simp [ratGL, Matrix.one_apply, apply_ite (algebraMap E (Ad E))])))
    rw [this, map_one]
    rfl
end Lattice
section Cusp
variable {φ ψ : GA E a → ℂ}
omit [IsTotallyComplex E] in

theorem integrableOn_unip (hc : Continuous φ) (hl : ∀ γ g, φ (ratGL E a γ * g) = φ g) {r : ℕ}
    [MeasurableSpace (BlockIx a r → Ad E)] [BorelSpace (BlockIx a r → Ad E)] (ν : Measure (BlockIx a r → Ad E))
    [ν.IsAddHaarMeasure] {𝓕 : Set (BlockIx a r → Ad E)} (h𝓕 : IsAddFundamentalDomain (ratN E a r) 𝓕 ν) (g : GA E a) :
    IntegrableOn (fun x => φ (unip x * g)) 𝓕 ν := by
  haveI := GlobalTheory.AdelicUnitaryTop.secondCountable_adele E
  haveI := GlobalTheory.ConstNotCusp.discreteTopology_ratN E a r
  haveI : Countable (ratN E a r) := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  obtain ⟨K, hK, hcov⟩ := GlobalTheory.ConstNotCusp.exists_compact_ratN E a r
  have hf : Continuous fun x : BlockIx a r → Ad E => φ (unip x * g) := hc.comp (continuous_unip.mul continuous_const)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine Measure.integrableOn_of_bounded (M := C)
    (GlobalTheory.measure_addFundamentalDomain_lt_top_of_cocompact _ hK hcov ν h𝓕).ne hf.aestronglyMeasurable
    (.of_forall fun x => ?_)
  obtain ⟨_, ⟨y, rfl⟩, hk⟩ := hcov x
  have := hC _ hk
  rw [unip_add, mul_assoc] at this
  exact (congrArg norm ((congrArg (fun u => φ (u * _)) (unip_algebraMap y)).trans (hl _ _))).symm.trans_le this
variable (E a) in

def cuspCont : Submodule ℂ (GA E a → ℂ) where
  carrier := {φ | Continuous φ ∧ (∀ γ g, φ (ratGL E a γ * g) = φ g) ∧ (∀ t g, φ (splitCentre E a t * g) = φ g) ∧
    IsCuspidal φ}
  zero_mem' := ⟨continuous_zero, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ => integral_zero _ _⟩
  add_mem' := fun {φ ψ} h h' =>
    ⟨h.1.add h'.1, fun γ g => congrArg₂ (· + ·) (h.2.1 γ g) (h'.2.1 γ g),
      fun t g => congrArg₂ (· + ·) (h.2.2.1 t g) (h'.2.2.1 t g), fun r h0 h1 _ _ ν 𝓕 hν h𝓕 g =>
        (integral_add (integrableOn_unip h.1 h.2.1 ν h𝓕 g) (integrableOn_unip h'.1 h'.2.1 ν h𝓕 g)).trans <| by
          rw [h.2.2.2 r h0 h1 ν 𝓕 hν h𝓕 g, h'.2.2.2 r h0 h1 ν 𝓕 hν h𝓕 g, add_zero]⟩
  smul_mem' := fun c φ h =>
    ⟨h.1.const_smul c, fun γ g => congrArg (c • ·) (h.2.1 γ g), fun t g => congrArg (c • ·) (h.2.2.1 t g),
      fun r h0 h1 _ _ ν 𝓕 hν h𝓕 g =>
        (integral_const_mul c _).trans (by rw [h.2.2.2 r h0 h1 ν 𝓕 hν h𝓕 g, mul_zero])⟩
theorem mul_right_mem_cuspCont (h : φ ∈ cuspCont E a) (k : GA E a) : (fun g => φ (g * k)) ∈ cuspCont E a :=
  ⟨h.1.comp (continuous_mul_const k), fun γ g => by simp only [mul_assoc, h.2.1],
    fun t g => by simp only [mul_assoc, h.2.2.1], fun r h0 h1 _ _ ν 𝓕 hν h𝓕 g => by
      simpa only [mul_assoc] using h.2.2.2 r h0 h1 ν 𝓕 hν h𝓕 (g * k)⟩
theorem mem_cuspCont_of_isCuspForm {φ : Sm E a} (h : IsCuspForm φ) (h' : ∀ t g, φ.1 (splitCentre E a t * g) = φ.1 g) :
    φ.1 ∈ cuspCont E a :=
  ⟨ContAut.continuous_of_isOpen_stab E a φ h.1.level, h.1.left, h', h.2⟩
theorem mem_cuspCont_of_le_one (ha : a ≤ 1) : φ ∈ cuspCont E a ↔ Continuous φ ∧ (∀ γ g, φ (ratGL E a γ * g) = φ g) ∧
    ∀ t g, φ (splitCentre E a t * g) = φ g :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2, fun r h0 h1 => by omega⟩⟩
theorem one_mem_cuspCont_iff : (fun _ => (1 : ℂ)) ∈ cuspCont E a ↔ a ≤ 1 :=
  ⟨fun h => not_lt.1 fun ha => GlobalTheory.ConstNotCusp.not_isCuspidal_oneFn E a ha h.2.2.2,
    fun ha => (mem_cuspCont_of_le_one ha).2 ⟨continuous_const, fun _ _ => rfl, fun _ _ => rfl⟩⟩
end Cusp
section L2
variable (μ : Measure (GA E a))
def fnClasses [μ.IsMulLeftInvariant] (S : Submodule ℂ (GA E a → ℂ)) : Submodule ℂ (L2 (latticeGL E a) μ) where
  carrier := {F | ∃ φ ∈ S, lift (latticeGL E a) F =ᵐ[μ] φ}
  zero_mem' := ⟨0, zero_mem _, ae_quotMeasure_iff.1 (Lp.coeFn_zero ℂ 2 _)⟩
  add_mem' := fun {F F'} ⟨_, h, e⟩ ⟨_, h', e'⟩ =>
    ⟨_, add_mem h h', Filter.EventuallyEq.trans (ae_quotMeasure_iff.1 (Lp.coeFn_add F F')) (e.add e')⟩
  smul_mem' := fun c F ⟨_, h, e⟩ =>
    ⟨_, Submodule.smul_mem _ c h, Filter.EventuallyEq.trans (ae_quotMeasure_iff.1 (Lp.coeFn_smul c F)) (e.const_smul c)⟩
def cuspContinuousL2 [μ.IsMulLeftInvariant] : Submodule ℂ (L2 (latticeGL E a) μ) := fnClasses μ (cuspCont E a)
def L2cusp [μ.IsMulLeftInvariant] : Submodule ℂ (L2 (latticeGL E a) μ) := (cuspContinuousL2 μ).topologicalClosure
def classes (V : Submodule ℂ (Sm E a)) (μ : Measure (GA E a)) [μ.IsMulLeftInvariant] :
    Submodule ℂ (L2 (latticeGL E a) μ) where
  carrier := {F | ∃ φ ∈ V, lift (latticeGL E a) F =ᵐ[μ] φ.1}
  zero_mem' := ⟨0, zero_mem _, ae_quotMeasure_iff.1 (Lp.coeFn_zero ℂ 2 _)⟩
  add_mem' := fun {F F'} ⟨_, h, e⟩ ⟨_, h', e'⟩ =>
    ⟨_, add_mem h h', Filter.EventuallyEq.trans (ae_quotMeasure_iff.1 (Lp.coeFn_add F F')) (e.add e')⟩
  smul_mem' := fun c F ⟨_, h, e⟩ =>
    ⟨_, Submodule.smul_mem _ c h, Filter.EventuallyEq.trans (ae_quotMeasure_iff.1 (Lp.coeFn_smul c F)) (e.const_smul c)⟩
variable {μ} {φ : GA E a → ℂ} {V : Submodule ℂ (Sm E a)} {F : L2 (latticeGL E a) μ}
section Left
variable [μ.IsMulLeftInvariant]
theorem mem_L2cusp_of_ae_eq (hφ : φ ∈ cuspCont E a) (e : lift (latticeGL E a) F =ᵐ[μ] φ) : F ∈ L2cusp μ :=
  Submodule.le_topologicalClosure _ ⟨φ, hφ, e⟩
theorem toL2_mem_cuspidal (h : MemL2Quotient (latticeGL E a) μ φ) (hφ : φ ∈ cuspCont E a) : h.toL2 ∈ L2cusp μ :=
  mem_L2cusp_of_ae_eq hφ h.lift_toL2_ae_eq
theorem closure_classes_le_L2cusp (h : ∀ φ ∈ V, IsCuspForm φ)
    (h' : ∀ φ ∈ V, ∀ t g, φ.1 (splitCentre E a t * g) = φ.1 g) : (classes V μ).topologicalClosure ≤ L2cusp μ :=
  Submodule.topologicalClosure_mono fun _ ⟨φ, hφ, e⟩ => ⟨_, mem_cuspCont_of_isCuspForm (h φ hφ) (h' φ hφ), e⟩
theorem classes_le_L2cusp (h : ∀ φ ∈ V, IsCuspForm φ)
    (h' : ∀ φ ∈ V, ∀ t g, φ.1 (splitCentre E a t * g) = φ.1 g) : classes V μ ≤ L2cusp μ :=
  (Submodule.le_topologicalClosure _).trans (closure_classes_le_L2cusp h h')
variable (μ) in

theorem isClosed_L2cusp : IsClosed (L2cusp μ : Set (L2 (latticeGL E a) μ)) := Submodule.isClosed_topologicalClosure _
variable (μ) in

instance completeSpace_L2cusp : CompleteSpace (L2cusp μ) := (isClosed_L2cusp μ).completeSpace_coe
end Left
section Haar
variable [μ.IsHaarMeasure]
theorem toL2_ne_zero (h : MemL2Quotient (latticeGL E a) μ φ) (hc : Continuous φ) (h0 : φ ≠ 0) : h.toL2 ≠ 0 := fun e =>
  h0 ((Continuous.ae_eq_iff_eq μ hc continuous_zero).1
    (h.lift_toL2_ae_eq.symm.trans (e ▸ ae_quotMeasure_iff.1 (Lp.coeFn_zero ℂ 2 _))))
variable (μ V) in

def toL2ₗ (h : ∀ φ ∈ V, MemL2Quotient (latticeGL E a) μ φ.1) : V →ₗ[ℂ] L2 (latticeGL E a) μ where
  toFun φ := (h φ φ.2).toL2
  map_add' φ ψ := MemLp.toLp_add (h φ φ.2).2 (h ψ ψ.2).2
  map_smul' c φ := MemLp.toLp_const_smul c (h φ φ.2).2
variable [μ.IsMulRightInvariant]
variable (μ) in

theorem isSubrep_L2cusp : IsSubrep (R (latticeGL E a) μ) (L2cusp μ) :=
  isSubrep_topologicalClosure fun g F ⟨_, h, e⟩ => ⟨_, mul_right_mem_cuspCont h g,
    (lift_R g F).trans ((measurePreserving_mul_right μ g).quasiMeasurePreserving.ae e)⟩
variable (μ) in

abbrev Rcusp : GA E a →* (L2cusp μ →L[ℂ] L2cusp μ) := (isSubrep_L2cusp μ).rep
end Haar
end L2
section RankOne
variable {μ : Measure (GA E 1)} [μ.IsHaarMeasure]
theorem memL2_of_rank_one {φ : GA E 1 → ℂ} (hc : Continuous φ) (h : LeftInv (latticeGL E 1) φ) : MemL2Quotient (latticeGL E 1) μ φ := by
  have hd := isFundamentalDomain_stdDom (latticeGL E 1) μ
  obtain ⟨K, hK, hcov⟩ := exists_compact_latticeGL E
  refine (memL2_iff_fundamental_domain hd).2 ⟨h, (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 ?_⟩
  simpa only [← _root_.norm_pow] using (GlobalTheory.integrableOn_fundamentalDomain_of_cocompact _ _ K hK hcov μ inferInstance _ hd
    (fun g => φ g ^ 2) (hc.pow 2) fun γ hγ g => by rw [h γ hγ]).norm
variable (μ) in

theorem exists_one_mem_L2cusp : ∃ F ∈ L2cusp μ, F ≠ 0 ∧ lift (latticeGL E 1) F =ᵐ[μ] fun _ => 1 :=
  have h : MemL2Quotient (latticeGL E 1) μ fun _ => 1 := memL2_of_rank_one continuous_const fun _ _ _ => rfl
  ⟨h.toL2, toL2_mem_cuspidal h (one_mem_cuspCont_iff.2 le_rfl),
    toL2_ne_zero h continuous_const fun e => one_ne_zero (congrFun e 1), h.lift_toL2_ae_eq⟩
end RankOne
example (μ : Measure (GA E 1)) [μ.IsHaarMeasure] :
    classes (CuspSub.triv E le_rfl).V μ ≠ ⊥ ∧ classes (CuspSub.triv E le_rfl).V μ ≤ L2cusp μ := by
  obtain ⟨F, -, h0, e⟩ := exists_one_mem_L2cusp μ
  refine ⟨(Submodule.ne_bot_iff _).2 ⟨F, ⟨oneFn E 1, Submodule.mem_span_singleton_self _, e⟩, h0⟩,
    classes_le_L2cusp (CuspSub.triv E le_rfl).cusp fun φ hφ t g => ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hφ
  rfl
example : (fun _ => (1 : ℂ)) ∉ cuspCont E 2 := fun h => absurd (one_mem_cuspCont_iff.1 h) (by norm_num)
example (γ : GL (Fin 1) E) : ratGL E 1 γ ≠ splitCentre E 1 1 := fun e => by
  have h := congrArg (fun g => ideleNorm (E := E) (GeneralLinearGroup.det g)) e
  simp only [det_ratGL, det_splitCentre] at h
  exact (one_lt_ideleNorm_eIdele E).ne ((ideleNorm_principalIdele _).symm.trans h)
end GlobalTheory.CuspRep.CuspidalL2GL
end


