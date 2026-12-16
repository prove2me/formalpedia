-- Prove2me | solution 1 for GlobalTheory.TwU.IntegralHilbert90Unramified.exists_integral_h90_preimage_of_mem_intU_unramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:05:29.950593+00:00
-- url     : https://prove2.me/submissions/6e00f023-47a9-471f-a75e-b22b2cc8bcc4

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_68.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H90RangeEqNormOneOfIsQuad
import Definitions.hex_db.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteAdeleFieldIdentificationEqBaseChangeRingEq
import Definitions.hex_43.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralHilbert90DetHostField
import Definitions.hex_96.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralHilbert90FiniteIdelesTrivialWhereTrivial
import Theorems.hex_16.hex_ea.Thm_GlobalTheory_TwU_IntegralHilbert90Unramified_exists_finiteAdele_of_denom
import Theorems.hex_1a.hex_e5.Thm_GlobalTheory_TwU_IntegralHilbert90Unramified_adMap_val_eq_one_iff
import Theorems.hex_da.hex_76.Thm_GlobalTheory_TwU_IntegralHilbert90Unramified_exists_glue_of_int
import Theorems.hex_b3.hex_3d.Thm_GlobalTheory_TwU_IntegralHilbert90Unramified_exists_val_add_eq_one
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_2a.hex_e2.Thm_Formalism_L2_Col_ciXiUnitG_unit
import Theorems.hex_7c.hex_f8.Thm_Formalism_L2_DIV_sigR_sigR
import Theorems.hex_4e.hex_6e.Thm_Formalism_L2_G_Cmp_yK_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_4a.hex_e7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TmLin_apply
import Theorems.hex_64.hex_3b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TminusLin_apply
import Theorems.hex_8f.hex_d5.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLinF_apply
import Theorems.hex_4f.hex_7c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLin_apply
import Theorems.hex_ab.hex_c8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtuLin_apply
import Theorems.hex_ae.hex_1c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ZopLin_apply
import Theorems.hex_27.hex_da.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ecalLin_apply
import Theorems.hex_df.hex_d7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_yvLin_apply
import Theorems.hex_7c.hex_01.Thm_Formalism_MainNotions_G_CmpJ_scaleE_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3e.hex_4e.Thm_Formalism_UG_P_levelaf_tmul_mem
import Theorems.hex_07.hex_92.Thm_GlobalTheory_AdeleBaseChange_adMap_apply
import Theorems.hex_f0.hex_f3.Thm_GlobalTheory_AdeleBaseChange_exists_toAd
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective
import Theorems.hex_49.hex_6e.Thm_GlobalTheory_AdeleBaseChange_map_mem_int
import Theorems.hex_fc.hex_8e.Thm_GlobalTheory_AdeleBaseChange_map_surjective
import Theorems.hex_c9.hex_70.Thm_GlobalTheory_AdeleBaseChange_map_tmul_one
import Theorems.hex_d9.hex_3c.Thm_GlobalTheory_AdeleBaseChange_mem_int_of_map
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d0.hex_51.Thm_GlobalTheory_Mem_Col2_AdT_CongE_symm
import Theorems.hex_ee.hex_93.Thm_GlobalTheory_Mem_Col2_xiDet_one
import Theorems.hex_44.hex_55.Thm_GlobalTheory_Mem_DetClass_exists_eq_tmul_of_fixed
import Theorems.hex_ec.hex_e5.Thm_GlobalTheory_Mem_DetClass_sigR_sigR
import Theorems.hex_d7.hex_79.Thm_GlobalTheory_isAdIso_eq_afIso
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_3e.hex_e3.Thm_GlobalTheory_polyDerivLinear_apply
import Theorems.hex_95.hex_87.Thm_GlobalTheory_polyDeriv_C
import Theorems.hex_c7.hex_2e.Thm_GlobalTheory_polyDeriv_monomial
import Theorems.hex_6e.hex_33.Thm_GlobalTheory_polyDeriv_one
import Theorems.hex_5a.hex_23.Thm_GlobalTheory_polyDeriv_zero
import Theorems.hex_ab.hex_26.Thm_GlobalTheory_polyDeriv_zero_fun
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
import Theorems.hex_d3.hex_06.Thm_P2M_Formalism_L2_G_Cmp_localComponent_apply__d2a02488885a
import Theorems.hex_26.hex_66.Thm_P2M_GlobalTheory_TwU_IntegralHilbert90_localComponent_apply__1eecdaf6b7c4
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
attribute [local simp] Formalism.L2.G.Cmp.yK_apply
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TmLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TminusLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLinF_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtuLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ZopLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ecalLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.yvLin_apply
attribute [local simp] Formalism.MainNotions.G.CmpJ.scaleE_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.Mem.Col2.xiDet_one
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.polyDerivLinear_apply
attribute [local simp] GlobalTheory.polyDeriv_C
attribute [local simp] GlobalTheory.polyDeriv_monomial
attribute [local simp] GlobalTheory.polyDeriv_one
attribute [local simp] GlobalTheory.polyDeriv_zero
attribute [local simp] GlobalTheory.polyDeriv_zero_fun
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
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.IntegralHilbert90Unramified
open GlobalTheory.AdeleBaseChange GlobalTheory.TwU.IntegralHilbert90
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.TwU.IntegralHilbert90Unramified
theorem _root_.solution (σ : E →ₐ[F] E) (hσ : IsConjOf σ) [Algebra.Unramified (𝓞 F) (𝓞 E)]
    (d : (AfE F E)ˣ) (hU : d ∈ U1 σ) (hd : d ∈ intU F E) :
    ∃ x ∈ intU F E, h90 σ x = d ∧ ∀ P : HeightOneSpectrum (𝓞 E),
      (∀ P' : HeightOneSpectrum (𝓞 E), P'.under (𝓞 F) = P.under (𝓞 F) → GlobalTheory.Mem.Col2.afIso F E (d : AfE F E) P' = 1) →
        GlobalTheory.Mem.Col2.afIso F E (x : AfE F E) P = 1 := by
  classical
  obtain ⟨ι, hι⟩ := exists_toAd F E

  have hιaf : ∀ y, ι y = GlobalTheory.Mem.Col2.afIso F E y := by
    intro y
    let e : AfE F E ≃+* FiniteAdeleRing (𝓞 E) E := RingEquiv.ofBijective ι ⟨map_injective hι, map_surjective hι⟩
    have he : GlobalTheory.TwU.IsAdIso e := by
      refine ⟨fun x => map_tmul_one hι x, fun y => ⟨fun hy P => ?_, fun h => ?_⟩⟩
      · exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (map_mem_int hι hy P)
      · exact mem_int_of_map hι fun P => (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (h P)
    exact GlobalTheory.isAdIso_eq_afIso F E e he y
  let S : HeightOneSpectrum (𝓞 F) → Prop := fun v => ∀ P' : HeightOneSpectrum (𝓞 E), P'.under (𝓞 F) = v → ι d P' = 1
  have hσσ : ∀ x, σ (σ x) = x := hσ.2.1
  have htr : ∀ x, ∃ t : F, x + σ x = algebraMap F E t := fun x => by
    obtain ⟨t, ht⟩ := hσ.2.2 (x + σ x) (by rw [map_add, hσσ, add_comm])
    exact ⟨t, ht.symm⟩
  set sR := sigR σ (FiniteAdeleRing (𝓞 F) F) with hsR
  have hss : ∀ z, sR (sR z) = z := GlobalTheory.Mem.DetClass.sigR_sigR hσσ
  have hdd : (d : AfE F E) * sR d = 1 := congrArg Units.val hU
  obtain ⟨hdI, hdI'⟩ := (Submonoid.mem_units_iff _ _).1 hd
  have hstarO : ∀ o : 𝓞 E, ∃ o' : 𝓞 E, algebraMap (𝓞 E) E o' = σ (algebraMap (𝓞 E) E o) := fun o =>
    ⟨RingOfIntegers.mapAlgHom σ o, rfl⟩
  have hsR_int : ∀ z ∈ RInt F E, sR z ∈ RInt F E := by
    intro z hz
    have h : RInt F E ≤ (RInt F E).comap sR := by
      show Subring.closure _ ≤ _
      refine Subring.closure_le.2 ?_
      rintro _ (⟨⟨x, o, rfl⟩, rfl⟩ | ⟨y, rfl⟩)
      · obtain ⟨o', ho'⟩ := hstarO o
        show σ (algebraMap (𝓞 E) E o) ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F) ∈ RInt F E
        exact Subring.subset_closure (Or.inl ⟨⟨_, o', ho'⟩, rfl⟩)
      · show σ 1 ⊗ₜ[F] (y : FiniteAdeleRing (𝓞 F) F) ∈ RInt F E
        rw [map_one]
        exact Subring.subset_closure (Or.inr ⟨y, rfl⟩)
    exact h hz
  have hint : ∀ z ∈ RInt F E, ∀ P, Valued.v (ι z P) ≤ 1 := fun z hz P =>
    (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (map_mem_int hι hz P)
  have hOint : ∀ (o : 𝓞 E) (P : HeightOneSpectrum (𝓞 E)),
      Valued.v (algebraMap E (P.adicCompletion E) (algebraMap (𝓞 E) E o)) ≤ 1 := fun o P => by
    have h := hint _ (Formalism.UG.P.levelaf_tmul_mem o (one_mem (intAd F))) P
    rw [map_tmul_one hι] at h
    exact h
  have hval1 : ∀ u w : AfE F E, u ∈ RInt F E → w ∈ RInt F E → u * w = 1 → ∀ P, Valued.v (ι u P) = 1 := by
    intro u w hu hw huw P
    refine le_antisymm (hint u hu P) ?_
    have h : ι u P * ι w P = 1 := by
      rw [← localComponent_apply₂, ← localComponent_apply₂, ← map_mul, ← map_mul, huw, map_one, map_one]
    calc (1 : WithZero (Multiplicative ℤ)) = Valued.v (ι u P) * Valued.v (ι w P) := by rw [← map_mul, h, map_one]
      _ ≤ Valued.v (ι u P) := mul_le_of_le_one_right' (hint w hw P)
  have hsdv : ∀ P, Valued.v (ι (sR d) P) = 1 := hval1 _ (sR ((d⁻¹ : (AfE F E)ˣ) : AfE F E)) (hsR_int _ hdI)
    (hsR_int _ hdI') (by rw [← map_mul, Units.mul_inv, map_one])
  have hd1 : ∀ P : HeightOneSpectrum (𝓞 E), S (P.under (𝓞 F)) → ι d P = 1 := fun P h => h P rfl

  have hloc : ∀ v : HeightOneSpectrum (𝓞 F), ∃ o : 𝓞 E, (S v → o = 0) ∧ (¬ S v → ∀ P : HeightOneSpectrum (𝓞 E),
      P.under (𝓞 F) = v → ∃ Q : HeightOneSpectrum (𝓞 E), Q.under (𝓞 F) = v ∧
        Valued.v (algebraMap E _ (algebraMap (𝓞 E) E o) + ι d Q * algebraMap E _ (σ (algebraMap (𝓞 E) E o))) = 1) := by
    intro v
    by_cases hv : S v
    · exact ⟨0, fun _ => rfl, fun h => absurd hv h⟩
    · by_cases h : ∃ P : HeightOneSpectrum (𝓞 E), P.under (𝓞 F) = v
      · obtain ⟨P, hP⟩ := h
        obtain ⟨o, ho⟩ := exists_val_add_eq_one σ hσ P (ι d P) (hint _ hdI P)
        exact ⟨o, fun h' => absurd h' hv, fun _ _ _ => ⟨P, hP, ho⟩⟩
      · exact ⟨0, fun h' => absurd h' hv, fun _ P hP => absurd ⟨P, hP⟩ h⟩
  choose f hf0 hfgood using hloc
  obtain ⟨a, ha⟩ := exists_glue_of_int f
  have haι : ∀ P, ι a P = algebraMap E _ (algebraMap (𝓞 E) E (f (P.under (𝓞 F)))) := by
    intro P
    have h := ha (AlgHom.id F E) ι hι P
    have e : sigR (AlgHom.id F E) (FiniteAdeleRing (𝓞 F) F) a = a := by
      show (Algebra.TensorProduct.map (AlgHom.id F E) (AlgHom.id F (FiniteAdeleRing (𝓞 F) F))).toRingHom a = a
      rw [Algebra.TensorProduct.map_id]
      rfl
    rw [e] at h
    exact h
  have haσ : ∀ P, ι (sR a) P = algebraMap E _ (σ (algebraMap (𝓞 E) E (f (P.under (𝓞 F))))) :=
    fun P => ha σ ι hι P
  obtain ⟨ε, hε⟩ := exists_finiteAdele_of_denom (fun v => if S v then (1 : F) else 0) 1 one_pos (fun v => by
    split_ifs <;> simp)
  have hεP : ∀ P : HeightOneSpectrum (𝓞 E), adMap F E ε P = if S (P.under (𝓞 F)) then 1 else 0 := by
    intro P
    rw [adMap_apply, hε]
    split_ifs <;> simp
  set T : AfE F E := (1 : E) ⊗ₜ[F] ε with hT
  set x0 : AfE F E := T + a + d * sR a with hx0
  have hιT : ∀ P, ι T P = if S (P.under (𝓞 F)) then 1 else 0 := fun P => by
    rw [hT, hι, map_one, one_mul]
    exact hεP P
  have ιx : ∀ P, ι x0 P = (if S (P.under (𝓞 F)) then 1 else 0) + algebraMap E _ (algebraMap (𝓞 E) E (f (P.under (𝓞 F)))) +
      ι d P * algebraMap E _ (σ (algebraMap (𝓞 E) E (f (P.under (𝓞 F))))) := by
    intro P
    rw [hx0, map_add, map_add, map_mul]
    show ι T P + ι a P + ι d P * ι (sR a) P = _
    rw [hιT, haι, haσ]
  have hxS : ∀ P : HeightOneSpectrum (𝓞 E), S (P.under (𝓞 F)) → ι x0 P = 1 := by
    intro P h
    rw [ιx, if_pos h, hf0 _ h]
    simp
  have hxN : ∀ P : HeightOneSpectrum (𝓞 E), ¬ S (P.under (𝓞 F)) → ι x0 P =
      algebraMap E _ (algebraMap (𝓞 E) E (f (P.under (𝓞 F)))) +
        ι d P * algebraMap E _ (σ (algebraMap (𝓞 E) E (f (P.under (𝓞 F))))) := by
    intro P h
    rw [ιx, if_neg h, zero_add]
  have hde : (d : AfE F E) * T = T := by
    apply map_injective hι
    refine FiniteAdeleRing.ext _ fun P => ?_
    rw [map_mul]
    show ι d P * ι T P = ι T P
    rw [hιT]
    split_ifs with h
    · rw [hd1 P h, one_mul]
    · rw [mul_zero]
  have hsT : sR T = T := by
    show σ 1 ⊗ₜ[F] ε = _
    rw [map_one]
  have hsx : sR x0 = T + sR a + sR d * a := by
    rw [hx0, map_add, map_add, map_mul, hsT, hss]
  have hrel : x0 = d * sR x0 := by
    rw [hsx, hx0]
    linear_combination (-1 : AfE F E) * hde - a * hdd
  have hsx2 : sR x0 = sR d * x0 := by
    have h := congrArg sR hrel
    rwa [map_mul, hss] at h
  obtain ⟨n, hn⟩ := GlobalTheory.Mem.DetClass.exists_eq_tmul_of_fixed htr (x0 * sR x0) (by rw [map_mul, hss, mul_comm])
  have hnv : ∀ P, Valued.v (adMap F E n P) = Valued.v (ι x0 P) * Valued.v (ι x0 P) := by
    intro P
    have h : ι (x0 * sR x0) P = ι x0 P * (ι (sR d) P * ι x0 P) := by
      rw [hsx2, map_mul, map_mul]
      rfl
    rw [hn, hι, map_one, one_mul] at h
    rw [show adMap F E n P = _ from h, map_mul, map_mul, hsdv, one_mul]
  have hle : ∀ P, Valued.v (ι x0 P) ≤ 1 := by
    intro P
    by_cases hSP : S (P.under (𝓞 F))
    · rw [hxS P hSP, map_one]
    · rw [hxN P hSP]
      obtain ⟨o', ho'⟩ := hstarO (f (P.under (𝓞 F)))
      refine Valuation.map_add_le _ (hOint _ P) ?_
      rw [map_mul, ← ho']
      exact mul_le_one' (hint _ hdI P) (hOint _ P)
  have hx1 : ∀ P, Valued.v (ι x0 P) = 1 := by
    intro P
    by_cases hSP : S (P.under (𝓞 F))
    · rw [hxS P hSP, map_one]
    · obtain ⟨Q, hQ, hQv⟩ := hfgood _ hSP P rfl
      have hxQ : Valued.v (ι x0 Q) = 1 := by
        rw [hxN Q (hQ ▸ hSP), hQ]
        exact hQv
      have h1 : Valued.v (adMap F E n Q) = 1 := by rw [hnv, hxQ, one_mul]
      rw [adMap_val_eq_one_iff, hQ] at h1
      have h2 : Valued.v (adMap F E n P) = 1 := (adMap_val_eq_one_iff n P).2 h1
      rw [hnv] at h2
      refine le_antisymm (hle P) ?_
      calc (1 : WithZero (Multiplicative ℤ)) = Valued.v (ι x0 P) * Valued.v (ι x0 P) := h2.symm
        _ ≤ Valued.v (ι x0 P) := mul_le_of_le_one_right' (hle P)
  have hunitι : IsUnit (ι x0) := by
    rw [FiniteAdeleRing.isUnit_iff]
    refine ⟨fun P h => ?_, Filter.Eventually.of_forall hx1⟩
    have := hx1 P
    rw [h, map_zero] at this
    exact zero_ne_one this
  let e : AfE F E ≃+* FiniteAdeleRing (𝓞 E) E := RingEquiv.ofBijective ι ⟨map_injective hι, map_surjective hι⟩
  have hunit : IsUnit x0 := (isUnit_map_iff e x0).1 hunitι
  refine ⟨hunit.unit, ?_, ?_, ?_⟩
  · refine (Submonoid.mem_units_iff _ _).2 ⟨?_, ?_⟩
    · exact mem_int_of_map hι fun P => (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (hle P)
    · refine mem_int_of_map hι fun P => (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 ?_
      have h : ι x0 P * ι ((hunit.unit⁻¹ : (AfE F E)ˣ) : AfE F E) P = 1 := by
        rw [← localComponent_apply₂, ← localComponent_apply₂, ← map_mul, ← map_mul]
        rw [IsUnit.mul_val_inv hunit, map_one, map_one]
      have h' := congrArg Valued.v h
      rw [map_mul, hx1, one_mul, map_one] at h'
      exact h'.le
  · rw [h90, MonoidHom.div_apply, MonoidHom.id_apply, div_eq_iff_eq_mul]
    apply Units.ext
    rw [Units.val_mul]
    exact hrel
  · intro P hP
    rw [← hιaf]
    exact hxS P fun P' hP' => by rw [hιaf]; exact hP P' hP'
end GlobalTheory.TwU.IntegralHilbert90Unramified
