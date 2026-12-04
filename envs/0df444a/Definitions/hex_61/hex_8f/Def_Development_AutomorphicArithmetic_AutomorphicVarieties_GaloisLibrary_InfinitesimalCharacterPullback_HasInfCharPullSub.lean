-- Prove2me | Definitions.hex_61.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_InfinitesimalCharacterPullback_HasInfCharPullSub
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_InfinitesimalCharacterPullback_HasInfCharPullSub
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T16:09:38.235152+00:00
-- url     : https://prove2.me/theorems/618fdf4e-c148-5e03-a5c7-c0d5b5b4229f
-- title:
--   Has Inf Char Pull Sub
-- statement:
--   Definitions and structural lemmas for Has Inf Char Pull Sub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/InfinitesimalCharacterPullback/HasInfCharPullSub.lean

import Mathlib
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_a1.hex_88.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTransport
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_ac.hex_e6.Thm_GlobalTheory_AdelicU_one_le_height
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_a3.hex_d7.Thm_GlobalTheory_CuspRep_continuous_infEq
import Theorems.hex_c5.hex_15.Thm_GlobalTheory_CuspRep_coord_algebraMap
import Theorems.hex_a1.hex_a2.Thm_GlobalTheory_CuspRep_coord_atEmb
import Theorems.hex_1f.hex_d8.Thm_GlobalTheory_CuspRep_lieS_apply
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_ab.hex_cb.Thm_GlobalTheory_CuspRep_map_qdet
import Theorems.hex_7f.hex_36.Thm_GlobalTheory_CuspRep_pInf_algebraMap
import Theorems.hex_22.hex_f0.Thm_GlobalTheory_CuspRep_val_mem_invSet
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 Formalism.L2.Host Formalism.L2.Host.CT GlobalTheory.CuspRep
open scoped ContDiff
namespace UpperTheory.V.FieldIso
variable {E F : Type} [Field E] [NumberField E] [IsTotallyComplex E] [Field F] [NumberField F] [IsTotallyComplex F] {a : ℕ}
omit [NumberField E] in
theorem coord_conj (τ : E →+* ℂ) (x : Cinf E) :
    coord (ComplexEmbedding.conjugate τ) x = starRingEnd ℂ (coord τ x) := by
  have hne : ComplexEmbedding.conjugate τ ≠ τ := fun h =>
    InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex (InfinitePlace.mk τ))
      (InfinitePlace.isReal_mk_iff.2 (ComplexEmbedding.isReal_iff.2 h))
  unfold coord
  simp only [InfinitePlace.mk_conjugate_eq]
  rcases InfinitePlace.embedding_mk_eq τ with h | h
  · rw [if_pos h, if_neg (by rw [InfinitePlace.mk_conjugate_eq, h]; exact hne.symm)]; rfl
  · rw [if_pos (by rw [InfinitePlace.mk_conjugate_eq, h]), if_neg (by rw [h]; exact hne)]; simp
omit [NumberField E] [IsTotallyComplex E] in
theorem coord_embedding (w : InfinitePlace E) (x : Cinf E) : coord w.embedding x = x w := by
  unfold coord
  rw [if_pos (by rw [InfinitePlace.mk_embedding])]
  simp [InfinitePlace.mk_embedding]
omit [NumberField E] [IsTotallyComplex E] in
theorem coord_smul (τ : E →+* ℂ) (t : ℝ) (x : Cinf E) : coord τ (t • x) = t • coord τ x := by
  unfold coord
  split_ifs <;> simp
omit [NumberField E] [IsTotallyComplex E] in
theorem coord_star (τ : E →+* ℂ) (x : Cinf E) : coord τ (star x) = star (coord τ x) := by
  unfold coord
  split_ifs <;> simp
omit [IsTotallyComplex E] in
theorem norm_coord_le (τ : E →+* ℂ) (x : Cinf E) : ‖coord τ x‖ ≤ ‖x‖ := by
  unfold coord
  split_ifs
  · exact norm_le_pi_norm x _
  · exact (Complex.norm_conj _).trans_le (norm_le_pi_norm x _)
omit [NumberField E] [IsTotallyComplex E] in
theorem coord_atEmb_of_ne {τ τ' : E →+* ℂ} (h : InfinitePlace.mk τ' ≠ InfinitePlace.mk τ) (z : ℂ) :
    coord τ' (atEmb τ z) = 0 := by
  classical
  unfold coord atEmb
  split_ifs <;> simp [Pi.single_eq_of_ne h]
variable (j : E ≃+* F)
omit [NumberField E] [IsTotallyComplex E] [NumberField F] [IsTotallyComplex F] in

def cinf : Cinf E →+* Cinf F := RingHom.pi fun u => coord (u.embedding.comp (j : E →+* F))
omit [NumberField E] [NumberField F] [IsTotallyComplex F] in
theorem coord_cinf (τ : F →+* ℂ) (x : Cinf E) : coord τ (cinf j x) = coord (τ.comp (j : E →+* F)) x := by
  have h0 : cinf j x (InfinitePlace.mk τ) = coord ((InfinitePlace.mk τ).embedding.comp (j : E →+* F)) x := rfl
  conv_lhs => unfold coord
  split_ifs with h
  · exact h0.trans (by rw [h])
  · have h' := (InfinitePlace.embedding_mk_eq τ).resolve_left h
    change starRingEnd ℂ (cinf j x _) = _
    rw [h0, h']
    exact (congrArg (starRingEnd ℂ) (coord_conj (τ.comp (j : E →+* F)) x)).trans (starRingEnd_self_apply _)
omit [NumberField E] [NumberField F] [IsTotallyComplex F] in
theorem cinf_cinf (x : Cinf E) : cinf j.symm (cinf j x) = x := by
  funext w
  change coord (w.embedding.comp _) _ = _
  rw [coord_cinf, ← coord_embedding w x]
  congr 2
  ext y
  simp
omit [NumberField E] [NumberField F] in
theorem cinf_atEmb (τ : F →+* ℂ) (z : ℂ) : cinf j (atEmb (τ.comp (j : E →+* F)) z) = atEmb τ z := by
  funext u
  rw [← coord_embedding u (atEmb τ z)]
  change coord (u.embedding.comp _) _ = _
  generalize u.embedding = σ
  by_cases h : InfinitePlace.mk σ = InfinitePlace.mk τ
  · rcases InfinitePlace.mk_eq_iff.1 h.symm with rfl | rfl
    · rw [coord_atEmb, coord_atEmb]
    · rw [coord_conj, coord_atEmb]
      exact (coord_conj (τ.comp (j : E →+* F)) _).trans (by rw [coord_atEmb])
  · rw [coord_atEmb_of_ne h, coord_atEmb_of_ne]
    intro h'
    apply h
    ext y
    simpa [InfinitePlace.apply] using congrArg (fun w : InfinitePlace E => w (j.symm y)) h'
def adm : Ad E →+* Ad F :=
  RingHom.prodMap ((infEq F).toRingHom.comp ((cinf j).comp (infEq E).symm.toRingHom)) (finMap j)
theorem pInf_adm (x : Ad E) : pInf F (adm j x) = cinf j (pInf E x) := (infEq F).symm_apply_apply _
omit [IsTotallyComplex E] [IsTotallyComplex F] in
theorem finMap_algebraMap (k : E) : finMap j (algebraMap E (Af E) k) = algebraMap F (Af F) (j k) :=
  FiniteAdeleRing.ext _ fun v => by
    have h := compEquiv_symm_algebraMap j.symm v (j k)
    rw [RingEquiv.symm_apply_apply] at h
    exact h
omit [IsTotallyComplex E] [IsTotallyComplex F] in
theorem finMap_finMap (x : Af E) : finMap j.symm (finMap j x) = x := by
  have key : ∀ (v w : HeightOneSpectrum (𝓞 E)) (_ : w = v) (f : w.adicCompletion E → v.adicCompletion E),
      Continuous f → (∀ k : E, f (algebraMap E _ k) = algebraMap E _ k) → f (pLoc E w x) = pLoc E v x := by
    rintro _ v rfl f hf h
    exact congrFun ((HeightOneSpectrum.denseRange_algebraMap (K := E) v).equalizer hf continuous_id (funext h)) _
  refine FiniteAdeleRing.ext _ fun v => key v _ (plMap_symm_plMap j v)
    ((compEquiv j v).symm ∘ (compEquiv j.symm (plMap j v)).symm)
    ((continuous_compEquiv_symm _ _).comp (continuous_compEquiv_symm _ _)) fun k => ?_
  have h := compEquiv_symm_algebraMap j.symm (plMap j v) (j k)
  rw [RingEquiv.symm_apply_apply] at h
  rw [Function.comp_apply, h, compEquiv_symm_algebraMap]
theorem adm_adm (x : Ad E) : adm j.symm (adm j x) = x :=
  ad_ext (by rw [pInf_adm, pInf_adm, cinf_cinf]) (finMap_finMap j _)
theorem adm_algebraMap (k : E) : adm j (algebraMap E (Ad E) k) = algebraMap F (Ad F) (j k) :=
  ad_ext (funext fun u => by
    rw [pInf_adm, pInf_algebraMap]
    exact coord_algebraMap _ k) (finMap_algebraMap j k)
omit [IsTotallyComplex E] [IsTotallyComplex F] in
theorem norm_cinf_le (x : Cinf E) : ‖cinf j x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ => norm_coord_le _ x
omit [IsTotallyComplex E] [IsTotallyComplex F] in
variable (a) in

def lieMap : Lie E a →L[ℝ] Lie F a :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X i k => cinf j (X i k)
      map_add' := fun X Y => funext fun i => funext fun k => map_add (cinf j) _ _
      map_smul' := fun t X => funext fun i => funext fun k => funext fun u => coord_smul _ t _ }
omit [IsTotallyComplex E] [IsTotallyComplex F] in
theorem continuous_cinf : Continuous (cinf j) :=
  AddMonoidHomClass.continuous_of_bound (cinf j) 1 fun x => by simpa using norm_cinf_le j x
theorem continuous_adm : Continuous (adm j) := by
  have h : Continuous (infEq E).symm := continuous_pi fun w =>
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).continuous.comp
      (continuous_apply w)
  exact ((continuous_infEq F).comp ((continuous_cinf j).comp h)).prodMap (continuous_finMap j)
variable (a) in

def gaMap : GA E a →* GA F a := GeneralLinearGroup.map (adm j)
theorem gaMap_gaMap (g : GA E a) : gaMap a j.symm (gaMap a j g) = g :=
  Units.ext (Matrix.ext fun _ _ => adm_adm j _)
theorem pInf_gaMap (g : GA E a) : GeneralLinearGroup.map (pInf F) (gaMap a j g) =
    GeneralLinearGroup.map (cinf j) (GeneralLinearGroup.map (pInf E) g) :=
  Units.ext (Matrix.ext fun _ _ => pInf_adm j _)
theorem pFin_gaMap (g : GA E a) : GeneralLinearGroup.map (pFin F) (gaMap a j g) =
    GeneralLinearGroup.map (finMap j) (GeneralLinearGroup.map (pFin E) g) := rfl
theorem gaMap_infGL (y : GL (Fin a) (Cinf E)) :
    gaMap a j (infGL E a y) = infGL F a (GeneralLinearGroup.map (cinf j) y) :=
  ga_ext (by rw [pInf_gaMap, pInf_infGL, pInf_infGL]) (by rw [pFin_gaMap, pFin_infGL, pFin_infGL, map_one])
theorem gaMap_finGL (k : GL (Fin a) (Af E)) :
    gaMap a j (finGL E a k) = finGL F a (GeneralLinearGroup.map (finMap j) k) :=
  ga_ext (by rw [pInf_gaMap, pInf_finGL, pInf_finGL, map_one]) (by rw [pFin_gaMap, pFin_finGL, pFin_finGL])
theorem gaMap_ratGL (γ : GL (Fin a) E) :
    gaMap a j (ratGL E a γ) = ratGL F a (GeneralLinearGroup.map (j : E →+* F) γ) :=
  Units.ext (Matrix.ext fun _ _ => adm_algebraMap j _)
theorem chart_gaMap (φ : GA F a → ℂ) (g : GA E a) {x : Lie E a} (hx : x ∈ invSet E a) :
    chart (fun g => φ (gaMap a j g)) g x = chart φ (gaMap a j g) (lieMap a j x) ∧ lieMap a j x ∈ invSet F a := by
  obtain ⟨u, hu⟩ := id hx
  obtain rfl : x = toL u.val := hu.symm
  have e : lieMap a j (toL u.val) = toL (GeneralLinearGroup.map (cinf j) u).val := rfl
  rw [e, chart_val, chart_val, map_mul, gaMap_infGL]
  exact ⟨rfl, val_mem_invSet _⟩
theorem gaMap_mem_Sm {φ : GA F a → ℂ} (hφ : φ ∈ Sm F a) : (fun g => φ (gaMap a j g)) ∈ Sm E a := fun g =>
  ((hφ (gaMap a j g)).comp (lieMap a j).contDiff.contDiffOn
    fun _ hx => (chart_gaMap j φ g hx).2).congr fun _ hx => (chart_gaMap j φ g hx).1
variable (a) in

def pull : Sm F a ≃ₗ[ℂ] Sm E a where
  toFun φ := ⟨fun g => φ.1 (gaMap a j g), gaMap_mem_Sm j φ.2⟩
  invFun φ := ⟨fun g => φ.1 (gaMap a j.symm g), gaMap_mem_Sm j.symm φ.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := Subtype.ext <| funext fun g => congrArg φ.1 (gaMap_gaMap j.symm g)
  right_inv φ := Subtype.ext <| funext fun g => congrArg φ.1 (gaMap_gaMap j g)
theorem pull_apply (φ : Sm F a) (g : GA E a) : (pull a j φ).1 g = φ.1 (gaMap a j g) := rfl
theorem pull_pull (φ : Sm F a) : pull a j.symm (pull a j φ) = φ := (pull a j).left_inv φ
theorem rt_pull (h : GA E a) (φ : Sm F a) : rt E a h (pull a j φ) = pull a j (rt F a (gaMap a j h) φ) :=
  Subtype.ext <| funext fun g => congrArg φ.1 (map_mul (gaMap a j) g h)
theorem lie_pull (X : Lie E a) (φ : Sm F a) : lie E a X (pull a j φ) = pull a j (lie F a (lieMap a j X) φ) := by
  refine Subtype.ext <| funext fun g => ?_
  have e : chart (pull a j φ).1 g =ᶠ[𝓝 (oneL E a)] chart φ.1 (gaMap a j g) ∘ lieMap a j :=
    Filter.eventually_of_mem (isOpen_invSet.mem_nhds isUnit_one) fun x hx => (chart_gaMap j φ.1 g hx).1
  have h1 : lieMap a j (oneL E a) = oneL F a := map_one (cinf j).mapMatrix
  have h2 := HasFDerivAt.comp (oneL E a) (f := lieMap a j)
    (by rw [h1]; exact (differentiableAt_chart φ.2 (gaMap a j g)).hasFDerivAt) (lieMap a j).hasFDerivAt
  change fderiv ℝ _ _ X = fderiv ℝ _ _ _
  rw [e.fderiv_eq, h2.fderiv]
  rfl
omit [IsTotallyComplex E] [IsTotallyComplex F] in

def opMap : Op E a → Op F a
  | .fin k => .fin (GeneralLinearGroup.map (finMap j) k)
  | .cpt k => .cpt ⟨(cinf j).mapMatrix k.1, Matrix.mem_unitaryGroup_iff.2 (by
      have e : star ((cinf j).mapMatrix k.1) = (cinf j).mapMatrix (star k.1) :=
        Matrix.ext fun _ _ => funext fun u => (coord_star _ _).symm
      rw [e, ← map_mul, Matrix.mem_unitaryGroup_iff.1 k.2, map_one])⟩
  | .lie X => .lie (lieMap a j X)
theorem act_pull (o : Op E a) (φ : Sm F a) : act o (pull a j φ) = pull a j (act (opMap j o) φ) := by
  cases o with
  | fin k => exact (rt_pull j _ φ).trans (by rw [gaMap_finGL]; rfl)
  | cpt k =>
    refine (rt_pull j (infGL E a (Unitary.toUnits k)) φ).trans ?_
    rw [gaMap_infGL]
    exact congrArg (fun y => pull a j (rt F a (infGL F a y) φ)) (Units.ext rfl)
  | lie X => exact lie_pull j X φ
theorem pull_act (o : Op F a) (φ : Sm F a) : pull a j (act o φ) = act (opMap j.symm o) (pull a j φ) := by
  conv_lhs => rw [← pull_pull j φ, act_pull]
  exact pull_pull j.symm _
theorem Eop_pull (τ : F →+* ℂ) (i k : Fin a) (φ : Sm F a) :
    Eop (τ.comp (j : E →+* F)) i k (pull a j φ) = pull a j (Eop τ i k φ) := by
  have h : ∀ z, lieMap a j (toL (Matrix.single i k (atEmb (τ.comp (j : E →+* F)) z))) =
      toL (Matrix.single i k (atEmb τ z)) := fun z => by
    rw [← cinf_atEmb j τ z]
    exact Matrix.map_single i k _ (cinf j)
  simp only [Eop, lieS_apply, LinearMap.smul_apply, LinearMap.sub_apply, lie_pull, h, map_smul, map_sub]
theorem cap_pull (τ : F →+* ℂ) (u : ℂ) (φ : Sm F a) :
    cap (τ.comp (j : E →+* F)) u (pull a j φ) = pull a j (cap τ u φ) := by
  have h := map_qdet ((pull a j).conjAlgEquiv ℂ).toAlgHom (Eop (a := a) τ) (u + ((a : ℂ) - 1) / 2)
  have e : (fun i k => ((pull a j).conjAlgEquiv ℂ).toAlgHom (Eop τ i k)) = Eop (τ.comp (j : E →+* F)) := by
    funext i k
    refine LinearMap.ext fun ψ => ?_
    obtain ⟨ψ, rfl⟩ := (pull a j).surjective ψ
    rw [Eop_pull]
    change pull a j (Eop τ i k ((pull a j).symm (pull a j ψ))) = _
    rw [LinearEquiv.symm_apply_apply]
  rw [e] at h
  rw [cap, ← h, cap]
  generalize Formalism.REAL.qdet (Eop (a := a) τ) (u + ((a : ℂ) - 1) / 2) = z
  change pull a j (z ((pull a j).symm (pull a j φ))) = _
  rw [LinearEquiv.symm_apply_apply]
omit [NumberField E] [IsTotallyComplex E] [NumberField F] [IsTotallyComplex F] in
theorem exists_comp (τ : E →+* ℂ) : ∃ σ : F →+* ℂ, σ.comp (j : E →+* F) = τ :=
  ⟨τ.comp (j.symm : F →+* E), RingHom.ext fun x => by simp⟩
theorem Zalg_pull {z : Module.End ℂ (Sm E a)} (hz : z ∈ Zalg E a) :
    ∃ z' ∈ Zalg F a, ∀ φ, z (pull a j φ) = pull a j (z' φ) := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨τ, u, rfl⟩ := hx
    obtain ⟨σ, rfl⟩ := exists_comp j τ
    exact ⟨_, Algebra.subset_adjoin (by exact ⟨_, _, rfl⟩), cap_pull j σ u⟩
  | algebraMap c => exact ⟨_, Subalgebra.algebraMap_mem _ c, fun φ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', h1, h2⟩ := hx
    obtain ⟨y', h3, h4⟩ := hy
    exact ⟨x' + y', add_mem h1 h3, fun φ => by simp [h2, h4]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨x', h1, h2⟩ := hx
    obtain ⟨y', h3, h4⟩ := hy
    exact ⟨x' * y', mul_mem h1 h3, fun φ => by simp [h2, h4]⟩
omit [IsTotallyComplex E] [IsTotallyComplex F] in
theorem height_le (y : GL (Fin a) (Cinf E)) : height (GeneralLinearGroup.map (cinf j) y) ≤ height y := by
  have h1 : ∀ y : GL (Fin a) (Cinf E), ‖toL (GeneralLinearGroup.map (cinf j) y).val‖ ≤ ‖toL y.val‖ := fun y =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k =>
      (norm_cinf_le j _).trans ((norm_le_pi_norm _ _).trans (norm_le_pi_norm (toL y.val) _))
  have h3 := h1 y⁻¹
  rw [map_inv] at h3
  unfold height
  linarith [h1 y]
theorem isAutForm_pull {φ : Sm F a} (h : IsAutForm φ) : IsAutForm (pull a j φ) where
  left γ g := by rw [pull_apply, map_mul, gaMap_ratGL, h.left, pull_apply]
  level := by
    have hc : Continuous (GeneralLinearGroup.map (n := Fin a) (finMap j)) :=
      Continuous.units_map _ (continuous_id.matrix_map (continuous_finMap j))
    convert h.level.preimage hc using 1
    ext k
    exact (Eq.congr_left (act_pull j (.fin k) φ)).trans (pull a j).injective.eq_iff
  kfin := by
    have := h.kfin
    refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ (Set.range fun k => cptRep F a k φ)).map
      (pull a j).toLinearMap) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨_, rfl⟩, (act_pull j (.cpt k) φ).symm⟩
  zfin := by
    have := h.zfin
    refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ ((fun z : Module.End ℂ (Sm F a) => z φ) ''
      Zalg F a)).map (pull a j).toLinearMap) (Submodule.span_le.2 ?_)
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨z', h1, h2⟩ := Zalg_pull j hz
    exact ⟨_, Submodule.subset_span ⟨z', h1, rfl⟩, (h2 φ).symm⟩
  growth g := by
    obtain ⟨C, N, h1⟩ := h.growth (gaMap a j g)
    refine ⟨|C|, N, fun y => ?_⟩
    rw [pull_apply, map_mul, gaMap_infGL]
    have h0 := one_le_height (GeneralLinearGroup.map (cinf j) y)
    exact (h1 _).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by linarith) (height_le j y) N)
      (by positivity) (abs_nonneg C))
theorem gaMap_unip {r : ℕ} (x : BlockIx a r → Ad E) : gaMap a j (unip x) = unip fun p => adm j (x p) := by
  ext i k
  change adm j ((1 + nilM x : Matrix (Fin a) (Fin a) (Ad E)) i k) =
    (1 + nilM fun p => adm j (x p) : Matrix (Fin a) (Fin a) (Ad F)) i k
  simp only [nilM, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply, map_add]
  split_ifs <;> simp
theorem mem_ratN {r : ℕ} {x : BlockIx a r → Ad E} (hx : x ∈ ratN E a r) : (fun p => adm j (x p)) ∈ ratN F a r := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨fun p => j (y p), funext fun p => (adm_algebraMap j _).symm⟩
open MeasureTheory in
theorem isCuspidal_pull {φ : GA F a → ℂ} (hφ : IsCuspidal φ) : IsCuspidal fun g => φ (gaMap a j g) := by
  intro r h0 h1 _ _ μ 𝓕 hμ hF g
  let β : (BlockIx a r → Ad E) ≃ₜ+ (BlockIx a r → Ad F) :=
    { toFun := fun x p => adm j (x p)
      invFun := fun x p => adm j.symm (x p)
      left_inv := fun x => funext fun p => adm_adm j _
      right_inv := fun x => funext fun p => adm_adm j.symm _
      map_add' := fun x y => funext fun p => map_add (adm j) _ _
      continuous_toFun := continuous_pi fun p => (continuous_adm j).comp (continuous_apply p)
      continuous_invFun := continuous_pi fun p => (continuous_adm j.symm).comp (continuous_apply p) }
  let e : ratN F a r ≃ ratN E a r :=
    { toFun := fun y => ⟨β.symm y, mem_ratN j.symm y.2⟩
      invFun := fun x => ⟨β x, mem_ratN j x.2⟩
      left_inv := fun y => Subtype.ext (β.apply_symm_apply y)
      right_inv := fun x => Subtype.ext (β.symm_apply_apply x) }
  borelize (BlockIx a r → Ad F)
  let m := β.toHomeomorph.toMeasurableEquiv
  have h2 := hφ r h0 h1 (μ.map m) (m '' 𝓕) (β.isAddHaarMeasure_map μ)
    (hF.image_of_equiv m.toEquiv (MeasurePreserving.symm m ⟨m.measurable, rfl⟩).quasiMeasurePreserving e fun y x => by
      change β (β.symm y + x) = y + β x
      rw [map_add, β.apply_symm_apply]) (gaMap a j g)
  rw [m.measurableEmbedding.setIntegral_map, m.injective.preimage_image] at h2
  rw [← h2]
  congr 1
  funext x
  beta_reduce
  rw [map_mul, gaMap_unip]
  rfl
def pullSub (π : CuspSub F a) : CuspSub E a where
  V := π.V.map (pull a j).toLinearMap
  cusp := by rintro _ ⟨φ, hφ, rfl⟩; exact ⟨isAutForm_pull j (π.cusp φ hφ).1, isCuspidal_pull j (π.cusp φ hφ).2⟩
  stable := by
    rintro o _ ⟨φ, hφ, rfl⟩
    exact ⟨_, π.stable _ φ hφ, (act_pull j o φ).symm⟩
  ne_bot h := π.ne_bot ((Submodule.map_eq_bot_iff (e := pull a j)).1 h)
  irred W hW hs := by
    have h := π.irred (W.comap (pull a j).toLinearMap) (fun φ hφ => by
      obtain ⟨ψ, h1, h2⟩ := hW hφ
      rwa [← (pull a j).injective h2]) fun o φ hφ => by
      change pull a j (act o φ) ∈ W
      rw [pull_act]
      exact hs _ _ hφ
    have e := Submodule.map_comap_eq_of_surjective (f := (pull a j).toLinearMap) (pull a j).surjective W
    exact h.imp (fun h => by rw [← e, h, Submodule.map_bot]) fun h => by rw [← e, h]
section Sat
open GlobalTheory.LFun GlobalTheory.LFun.ConjPlace Formalism.UG GlobalTheory.PRep
section Doset
variable {K K' : Type} [Field K] [Field K'] (c : K ≃+* K') {O : Subring K} {O' : Subring K'}
  (hO : ∀ x, c x ∈ O' ↔ x ∈ O)
end Doset
end Sat
end UpperTheory.V.FieldIso


