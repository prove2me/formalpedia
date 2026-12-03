-- Prove2me | Definitions.hex_a0.hex_83.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SumTrWEqZeroOfFrobCoset
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SumTrWEqZeroOfFrobCoset
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T01:26:13.579764+00:00
-- url     : https://prove2.me/theorems/a08314af-c13f-5d3e-a2cb-0779a2568f07
-- title:
--   Sum Tr WEq Zero Of Frob Coset
-- statement:
--   Definitions and structural lemmas for Sum Tr WEq Zero Of Frob Coset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/SumTrWEqZeroOfFrobCoset.lean

import Mathlib
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_ee.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonodromyFreeSumIrreducibles
import Definitions.hex_8d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilGroupIsSemisimpleOfSemisimpleFrob
import Definitions.hex_72.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentTrace
import Definitions.hex_b8.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilDeligneSemisimple
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_HeckeGal_IsLAdicOf_frob
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_13.hex_26.Thm_GlobalTheory_LocLanglands_PlaceIso_refl
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_b2.hex_a9.Thm_GlobalTheory_SimpleCharIndep_linearIndependent_trace
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_SmGL_IsProductIso_comm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9b.hex_ce.Thm_GlobalTheory_SmGL_unrChar_apply
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_59.hex_a2.Thm_GlobalTheory_WeilDeligne_FrobSemisimple_isSemisimple_of_pow
import Theorems.hex_d7.hex_cc.Thm_GlobalTheory_WeilDeligne_IrrDecomp_exists_irr_list
import Theorems.hex_48.hex_77.Thm_GlobalTheory_WeilDeligne_IrrDecomp_isIrreducible_of_equiv
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_WeilDeligne_IsSmooth_finite_range
import Theorems.hex_fe.hex_ba.Thm_GlobalTheory_WeilDeligne_WDRep_isSemisimpleRepresentation_rho
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_94.hex_2a.Thm_GlobalTheory_WeilDeligne_exists_eq_zpow_mul
import Theorems.hex_b1.hex_7a.Thm_GlobalTheory_WeilDeligne_exists_pow_eq_pow_of_deg_eq
import Theorems.hex_bc.hex_41.Thm_GlobalTheory_WeilDeligne_isSemisimple_of_isSemisimple_frob
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
import Theorems.hex_98.hex_08.Thm_P2M_GlobalTheory_WeilDeligne_PrimDecomp_restrict__N_635e0edd781e
import Theorems.hex_6b.hex_30.Thm_P2M_GlobalTheory_WeilDeligne_PrimDecomp_restrict____apply_2c121a83bcca
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
attribute [local simp] P2M_GlobalTheory_WeilDeligne_PrimDecomp_restrict__N_635e0edd781e
attribute [local simp] P2M_GlobalTheory_WeilDeligne_PrimDecomp_restrict____apply_2c121a83bcca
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module
open GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
namespace GlobalTheory.VWeil
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
theorem exists_pow_frob_comm (ρ : Representation ℂ (Weil h) V) (hρ : IsSmooth ρ) :
    ∃ m : ℕ, 0 < m ∧ ∀ σ, Commute (ρ σ) (ρ (frob h) ^ m) := by
  classical
  have h1 : ∀ T : Set.range fun τ : Ine (F := E) A => ρ (ineIncl h τ),
      ∃ m : ℕ, 0 < m ∧ Commute T.1 (ρ (frob h) ^ m) := by
    rintro ⟨_, τ, rfl⟩
    obtain ⟨m, hm, hpow⟩ := exists_pow_eq_pow_of_deg_eq E Ω A w h V ρ hρ
      (ineIncl h τ * frob h * (ineIncl h τ)⁻¹) (frob h) (by simp)
    refine ⟨m, hm, ?_⟩
    rw [← map_pow, conj_pow] at hpow
    show ρ (ineIncl h τ) * _ = _ * ρ (ineIncl h τ)
    conv_rhs => rw [← hpow]
    rw [← map_pow, ← map_mul, ← map_mul, inv_mul_cancel_right]
  choose m hm hc using h1
  haveI := hρ.finite_range.fintype
  refine ⟨∏ T, m T, Finset.prod_pos fun T _ => hm T, fun σ => ?_⟩
  obtain ⟨τ, hτ⟩ := exists_eq_zpow_mul (deg_frob (h := h)) σ
  rw [hτ, map_mul]
  refine Commute.mul_left ?_ ?_
  · rw [← map_pow]
    exact ((Commute.refl (frob h)).zpow_left _).pow_right _ |>.map ρ
  · obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ ⟨_, τ, rfl⟩)
    rw [hk, pow_mul]
    exact (hc ⟨_, τ, rfl⟩).pow_right k
theorem isSemisimple_apply (ρ : Representation ℂ (Weil h) V) (hρ : IsSmooth ρ)
    (hss : ρ.IsSemisimpleRepresentation) (σ : Weil h) : End.IsSemisimple (ρ σ) := by
  classical
  obtain ⟨m, hm, hc⟩ := exists_pow_frob_comm ρ hρ
  refine isSemisimple_of_isSemisimple_frob E Ω A w h V ρ hρ (frob h) deg_frob
    (FrobSemisimple.isSemisimple_of_pow ((Group.isUnit _).map ρ) hm ?_) σ
  set T := ρ (frob h) ^ m with hT
  let p : ℂ[X] := ∏ μ ∈ (minpoly ℂ T).roots.toFinset, (X - C μ)
  refine End.isSemisimple_of_squarefree_aeval_eq_zero (p := p)
    (Separable.squarefree (separable_prod_X_sub_C_iff'.2 fun _ _ _ _ e => e)) ?_
  have hcp : ∀ g, Commute (ρ g) (aeval T p) := fun g => by
    simp only [p, map_prod]
    rw [aeval_eq_sum_range]
    exact Commute.sum_right _ _ _ fun i _ => ((hc g).pow_right i).smul_right _
  let K : Subrepresentation ρ := ⟨LinearMap.ker (aeval T p), fun g v hv => by
    rw [LinearMap.mem_ker, ← End.mul_apply, ← (hcp g).eq, End.mul_apply, LinearMap.mem_ker.1 hv,
      map_zero]⟩
  obtain ⟨Q, hQ⟩ := hss.exists_isCompl K
  have hinf : K.toSubmodule ⊓ Q.toSubmodule = ⊥ :=
    congrArg Subrepresentation.toSubmodule hQ.inf_eq_bot
  have hsup : K.toSubmodule ⊔ Q.toSubmodule = ⊤ :=
    congrArg Subrepresentation.toSubmodule hQ.sup_eq_top
  have hQT : ∀ v ∈ Q.toSubmodule, T v ∈ Q.toSubmodule := fun v hv => by
    rw [hT, ← map_pow]; exact Q.apply_mem_toSubmodule _ hv
  have hQ0 : Q.toSubmodule = ⊥ := by
    by_contra hne
    haveI : Nontrivial Q.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hne
    obtain ⟨μ, hμ⟩ := End.exists_eigenvalue (T.restrict hQT)
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv1 : T v = μ • (v : V) := congrArg Subtype.val hv.apply_eq_smul
    have hv0 : (v : V) ≠ 0 := fun e => hv.2 (Subtype.ext e)
    have hvT : End.HasEigenvector T μ v := ⟨End.mem_eigenspace_iff.2 hv1, hv0⟩
    have hroot : μ ∈ (minpoly ℂ T).roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots (minpoly.ne_zero_of_finite ℂ T)]
      exact End.hasEigenvalue_iff_isRoot.1 (End.hasEigenvalue_of_hasEigenvector hvT)
    have hK : (v : V) ∈ K.toSubmodule := by
      show aeval T p v = 0
      rw [End.aeval_apply_of_hasEigenvector hvT, show p.eval μ = 0 from ?_, zero_smul]
      simp only [p, eval_prod]
      exact Finset.prod_eq_zero hroot (by simp)
    exact hv0 ((Submodule.mem_bot ℂ).1 (hinf ▸ Submodule.mem_inf.2 ⟨hK, v.2⟩))
  rw [hQ0, sup_bot_eq] at hsup
  exact LinearMap.ker_eq_top.1 hsup
def wdOfRep (ρ : Representation ℂ (Weil h) V) (hρ : IsSmooth ρ)
    (hss : ρ.IsSemisimpleRepresentation) : WDRep h V where
  ρ := ρ
  N := 0
  smooth := hρ
  semisimple := isSemisimple_apply ρ hρ hss
  nilpotent := IsNilpotent.zero
  comm σ := by simp
@[simp] theorem wdOfRep_ρ (ρ : Representation ℂ (Weil h) V) (hρ : IsSmooth ρ)
    (hss : ρ.IsSemisimpleRepresentation) : (wdOfRep ρ hρ hss).ρ = ρ := rfl
@[simp] theorem wdOfRep_N (ρ : Representation ℂ (Weil h) V) (hρ : IsSmooth ρ)
    (hss : ρ.IsSemisimpleRepresentation) : (wdOfRep ρ hρ hss).N = 0 := rfl
theorem trace_eq_of_iso {V' : Type} [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
    {a : WDRep h V} {b : WDRep h V'} (hab : a.Iso b) (σ : Weil h) :
    LinearMap.trace ℂ V (a.ρ σ) = LinearMap.trace ℂ V' (b.ρ σ) := by
  obtain ⟨e, h1, -⟩ := hab
  rw [← LinearMap.trace_conj' (a.ρ σ) e]
  congr 1
  ext v
  simp [LinearEquiv.conj_apply, h1]
def trW (x : WD h) (σ : Weil h) : ℂ :=
  Quotient.lift (s := isoSetoid h) (fun a => LinearMap.trace ℂ _ (a.2.ρ σ))
    (fun _ _ hab => trace_eq_of_iso hab σ) x
@[simp] theorem trW_mk (a : WDRep h V) (σ : Weil h) :
    trW (WD.mk a) σ = LinearMap.trace ℂ V (a.ρ σ) :=
  (trace_eq_of_iso (WD.iso_std a) σ).symm
theorem trW_one (x : WD h) : trW x 1 = x.lpDim := by
  induction x using WD.ind with
  | hP n a => rw [trW_mk, WD.lpDim_mk, map_one, LinearMap.trace_one]
@[simp] theorem trW_lpSum (x y : WD h) (σ : Weil h) : trW (x.lpSum y) σ = trW x σ + trW y σ := by
  induction x using WD.ind with
  | hP n a =>
    induction y using WD.ind with
    | hP m b => rw [WD.lpSum_mk, trW_mk, trW_mk, trW_mk, WDRep.sum_ρ, LinearMap.trace_prodMap']
@[simp] theorem trW_lpChar (x y : WD h) (σ : Weil h) : trW (x.lpChar y) σ = trW x σ * trW y σ := by
  induction x using WD.ind with
  | hP n a =>
    induction y using WD.ind with
    | hP m b => rw [WD.lpChar_mk, trW_mk, trW_mk, trW_mk, WDRep.tensor_ρ, LinearMap.trace_tensorProduct']
@[simp] theorem trW_lpZero (σ : Weil h) : trW (WD.lpZero h) σ = 0 := by
  rw [WD.lpZero, trW_mk, Subsingleton.elim ((WDRep.diag h (ι := Fin 0) fun i => i.elim0).ρ σ) 0,
    map_zero]
theorem trW_sumList (l : List (WD h)) (σ : Weil h) :
    trW (sumList l) σ = (l.map fun x => trW x σ).sum := by
  induction l with
  | nil => exact trW_lpZero σ
  | cons x l ih =>
    rw [show sumList (x :: l) = x.lpSum (sumList l) from rfl, trW_lpSum, ih, List.map_cons,
      List.sum_cons]
@[simp] theorem trW_lpTwist (x : WD h) (χ : Weil h →* ℂˣ) (hχ : IsSmooth χ) (σ : Weil h) :
    trW (x.lpTwist χ hχ) σ = χ σ * trW x σ := by
  induction x using WD.ind with
  | hP n a => rw [WD.lpTwist_mk, trW_mk, trW_mk, WDRep.twist_ρ, map_smul, smul_eq_mul]
@[simp] theorem trW_lpOfChar (χ : Weil h →* ℂˣ) (hχ : IsSmooth χ) (σ : Weil h) :
    trW (WD.lpOfChar h χ hχ) σ = χ σ := by
  rw [WD.lpOfChar, trW_mk, WDRep.ofChars_ρ]
  have : (diagEnd fun _ : Fin 1 => (χ σ : ℂ)) = (χ σ : ℂ) • (1 : End ℂ (Fin 1 → ℂ)) :=
    LinearMap.ext fun v => funext fun i => by simp
  rw [this, map_smul, LinearMap.trace_one]
  simp
variable (h) in

abbrev IrrW : Type := {x : WD h // IsIrrWD x}
theorem isIrrWD_mk (a : WDRep h V) : IsIrrWD (WD.mk a) ↔ a.ρ.IsIrreducible := by
  constructor
  · rintro ⟨n, b, hb, hirr⟩
    obtain ⟨e, he, -⟩ := WD.mk_eq_mk.1 hb
    exact IrrDecomp.isIrreducible_of_equiv e he hirr
  · intro hirr
    obtain ⟨e, he, -⟩ := WD.iso_std a
    exact ⟨_, (WD.std a).2, (WD.sound (WD.iso_std _)).symm, IrrDecomp.isIrreducible_of_equiv e he hirr⟩
theorem nontrivial_of_irr {ρ : Representation ℂ (Weil h) V} (hρ : ρ.IsIrreducible) : Nontrivial V := by
  by_contra hV
  rw [not_nontrivial_iff_subsingleton] at hV
  exact bot_ne_top (α := Subrepresentation ρ)
    (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
theorem N_eq_zero_of_irr (a : WDRep h V) (hirr : a.ρ.IsIrreducible) : a.N = 0 := by
  have hq : ((normV w : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (one_lt_normV w)).ne'
  let S : Subrepresentation a.ρ := ⟨LinearMap.ker a.N, fun σ v hv => by
    have h1 := a.comm_apply σ v
    rw [LinearMap.mem_ker.1 hv, map_zero] at h1
    exact LinearMap.mem_ker.2 ((smul_eq_zero.1 h1.symm).resolve_left (zpow_ne_zero _ hq))⟩
  rcases hirr.eq_bot_or_eq_top S with hS | hS
  · exfalso
    have hinj : Function.Injective a.N := by
      rw [← LinearMap.ker_eq_bot]
      exact congrArg Subrepresentation.toSubmodule hS
    obtain ⟨m, hm⟩ := a.nilpotent
    have hinj' : Function.Injective (a.N ^ m) := by
      rw [End.coe_pow]; exact hinj.iterate m
    rw [hm] at hinj'
    have := nontrivial_of_irr hirr
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (hinj' (a₁ := v) (a₂ := 0) (by simp))
  · exact LinearMap.ker_eq_top.1 (congrArg Subrepresentation.toSubmodule hS)
def IrrW.ofRep (ρ : Representation ℂ (Weil h) V) (hρ : IsSmooth ρ) (hirr : ρ.IsIrreducible) :
    IrrW h :=
  ⟨WD.mk (wdOfRep ρ hρ inferInstance), (isIrrWD_mk _).2 hirr⟩
theorem isIrrWD_lpTwist {x : WD h} (hx : IsIrrWD x) (χ : Weil h →* ℂˣ) (hχ : IsSmooth χ) :
    IsIrrWD (x.lpTwist χ hχ) := by
  obtain ⟨n, a, rfl, ha⟩ := hx
  refine ⟨n, a.twist χ hχ, (WD.lpTwist_mk a χ hχ).symm, ?_⟩
  have hρ : ∀ g v, (a.twist χ hχ).ρ g v = ((χ g : ℂˣ) : ℂ) • a.ρ g v := fun _ _ => rfl
  let e : Subrepresentation (a.twist χ hχ).ρ ≃o Subrepresentation a.ρ :=
    { toFun := fun S => ⟨S.toSubmodule, fun g v hv => by
        have := S.toSubmodule.smul_mem (((χ g)⁻¹ : ℂˣ) : ℂ) (S.apply_mem_toSubmodule g hv)
        rw [hρ, smul_smul] at this
        simpa using this⟩
      invFun := fun S => ⟨S.toSubmodule, fun g v hv => by
        rw [hρ]; exact S.toSubmodule.smul_mem _ (S.apply_mem_toSubmodule g hv)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact e.isSimpleOrder_iff.2 ha
def IrrW.twist (χ : Weil h →* ℂˣ) (hχ : IsSmooth χ) (z : IrrW h) : IrrW h :=
  ⟨z.1.lpTwist χ hχ, isIrrWD_lpTwist z.2 χ hχ⟩
theorem isIrrWD_lpOfChar (χ : Weil h →* ℂˣ) (hχ : IsSmooth χ) : IsIrrWD (WD.lpOfChar h χ hχ) := by
  refine ⟨1, _, rfl, ?_⟩
  haveI : IsSimpleModule ℂ (Fin 1 → ℂ) := isSimpleModule_iff_finrank_eq_one.2 (by simp)
  refine { exists_pair_ne := ⟨⊥, ⊤, fun hbt => ?_⟩, eq_bot_or_eq_top := fun U => ?_ }
  · exact bot_ne_top (α := Submodule ℂ (Fin 1 → ℂ)) (congrArg Subrepresentation.toSubmodule hbt)
  · rcases eq_bot_or_eq_top U.toSubmodule with hU | hU
    · exact Or.inl (Subrepresentation.toSubmodule_injective hU)
    · exact Or.inr (Subrepresentation.toSubmodule_injective hU)
def IrrW.ofChar (χ : Weil h →* ℂˣ) (hχ : IsSmooth χ) : IrrW h :=
  ⟨WD.lpOfChar h χ hχ, isIrrWD_lpOfChar χ hχ⟩
theorem linearIndependent_trW : LinearIndependent ℂ fun z : IrrW h => trW z.1 := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  choose n a ha hirr using fun z : IrrW h => z.2
  have key := SimpleCharIndep.linearIndependent_trace (MonoidAlgebra ℂ (Weil h)) s
    (fun z => (a z).ρ.asModule)
    (fun z => (Representation.irreducible_iff_isSimpleModule_asModule _).1 (hirr z)) (by
      rintro z z' ⟨e⟩
      refine Subtype.ext (Subtype.ext ?_)
      rw [← ha z, ← ha z']
      refine WD.sound ⟨((a z).ρ.asModuleEquiv.symm.trans (e.restrictScalars ℂ)).trans
        (a z').ρ.asModuleEquiv, fun σ v => ?_, fun v => ?_⟩
      · show (a z').ρ.asModuleEquiv (e ((a z).ρ.asModuleEquiv.symm ((a z).ρ σ v))) =
          (a z').ρ σ ((a z').ρ.asModuleEquiv (e ((a z).ρ.asModuleEquiv.symm v)))
        rw [Representation.asModuleEquiv_symm_map_rho, map_smul,
          Representation.asModuleEquiv_map_smul, MonoidAlgebra.of_apply,
          Representation.asAlgebraHom_single_one]
      · simp [N_eq_zero_of_irr _ (hirr _)])
  rw [Fintype.linearIndependent_iff] at key ⊢
  intro g hg
  refine key g (funext fun t => ?_)
  have hl : ∀ (z : s) (t : MonoidAlgebra ℂ (Weil h)), LinearMap.trace ℂ ((a z).ρ.asModule)
      (Algebra.lsmul ℂ ℂ ((a z).ρ.asModule) t) =
      LinearMap.trace ℂ _ ((a z).ρ.asAlgebraHom t) := fun _ _ => rfl
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hl]
  induction t using MonoidAlgebra.induction_on with
  | of σ =>
    have := congr_fun hg σ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Function.comp] at this
    rw [← this]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← ha z, trW_mk, MonoidAlgebra.of_apply, Representation.asAlgebraHom_single_one]
  | add t t' ht ht' => simp only [map_add, mul_add, Finset.sum_add_distrib, ht, ht', add_zero]
  | smul c t ht =>
    simp only [map_smul, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, ht, mul_zero]
variable (h) in

def frobCoset (r : ℕ) : Set (Weil h) := {τ | deg τ = -(r : ℤ)}
@[simp] theorem mem_frobCoset {r : ℕ} {τ : Weil h} : τ ∈ frobCoset h r ↔ deg τ = -(r : ℤ) := Iff.rfl
variable (w) in

def qPowC (s : ℂ) : ℂˣ :=
  Units.mk0 (((normV w : ℕ) : ℂ) ^ s) (by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
    exact Or.inl (Nat.cast_ne_zero.mpr (one_lt_normV w).ne_bot))
omit [IsAlgClosure E Ω] in

@[simp] theorem coe_qPowC (s : ℂ) : (qPowC w s : ℂ) = ((normV w : ℕ) : ℂ) ^ s := rfl
variable (h) in

def absChar (s : ℂ) : Weil h →* ℂˣ := unrChar h (qPowC w s)
theorem isSmooth_absChar (s : ℂ) : IsSmooth (absChar h s) := isSmooth_unrChar h _
theorem absChar_apply (s : ℂ) (σ : Weil h) :
    (absChar h s σ : ℂ) = ((normV w : ℕ) : ℂ) ^ (s * deg σ) := by
  rw [absChar, unrChar_apply, Units.val_zpow_eq_zpow_val, coe_qPowC, mul_comm,
    Complex.cpow_int_mul]
theorem absChar_of_mem_frobCoset (s : ℂ) {r : ℕ} {τ : Weil h} (hτ : τ ∈ frobCoset h r) :
    (absChar h s τ : ℂ) = ((normV w : ℕ) : ℂ) ^ (-(r * s)) := by
  rw [absChar_apply, mem_frobCoset.1 hτ]
  congr 1
  push_cast; ring
@[simp] theorem absChar_zero : absChar h 0 = 1 :=
  MonoidHom.ext fun σ => Units.ext (by simp [absChar_apply])
section Artin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
end Artin
variable (h) in

abbrev VR : Type := IrrW h →₀ ℚ
namespace VR
def irr (z : IrrW h) : VR h := Finsupp.single z 1
variable (h) in

def dim : VR h →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ fun z : IrrW h => (z.1.lpDim : ℚ)
def tr (τ : Weil h) : VR h →ₗ[ℚ] ℂ := Finsupp.linearCombination ℚ fun z : IrrW h => trW z.1 τ
def twist (χ : Weil h →* ℂˣ) (hχ : IsSmooth χ) : VR h →ₗ[ℚ] VR h :=
  Finsupp.lmapDomain ℚ ℚ (IrrW.twist χ hχ)
def tw (s : ℂ) : VR h →ₗ[ℚ] VR h := twist (absChar h s) (isSmooth_absChar s)
variable (h) in

def posCone : Submodule ℚ≥0 (VR h) where
  carrier := {x | ∀ z, 0 ≤ x z}
  zero_mem' _ := le_rfl
  add_mem' hx hy z := add_nonneg (hx z) (hy z)
  smul_mem' c _ hx z := mul_nonneg c.2 (hx z)
variable (h) in

def intLattice : Submodule ℤ (VR h) where
  carrier := {x | ∀ z, ∃ m : ℤ, x z = m}
  zero_mem' _ := ⟨0, by simp⟩
  add_mem' {x y} hx hy z := by
    obtain ⟨m, hm⟩ := hx z
    obtain ⟨n, hn⟩ := hy z
    exact ⟨m + n, by simp [hm, hn]⟩
  smul_mem' c x hx z := by
    obtain ⟨m, hm⟩ := hx z
    exact ⟨c * m, by simp [hm]⟩
@[simp] theorem dim_irr (z : IrrW h) : dim h (irr z) = z.1.lpDim := by simp [dim, irr]
@[simp] theorem tr_irr (τ : Weil h) (z : IrrW h) : tr τ (irr z) = trW z.1 τ := by simp [tr, irr]
@[simp] theorem twist_irr (χ : Weil h →* ℂˣ) (hχ : IsSmooth χ) (z : IrrW h) :
    twist χ hχ (irr z) = irr (z.twist χ hχ) := by simp [twist, irr]
theorem tr_apply (τ : Weil h) (x : VR h) : tr τ x = ∑ z ∈ x.support, (x z : ℂ) * trW z.1 τ := by
  simp [tr, Finsupp.linearCombination_apply, Finsupp.sum, Rat.smul_def]
theorem dim_apply (x : VR h) : dim h x = ∑ z ∈ x.support, x z * (z.1.lpDim : ℚ) := by
  simp [dim, Finsupp.linearCombination_apply, Finsupp.sum]
theorem irr_mem_posCone (z : IrrW h) : irr z ∈ posCone h := fun y => by
  classical
  rw [irr, Finsupp.single_apply]; split_ifs <;> norm_num
theorem eq_sum_irr (x : VR h) : x = ∑ z ∈ x.support, x z • irr z := by
  conv_lhs => rw [← Finsupp.sum_single x]
  simp [Finsupp.sum, irr]
theorem tr_one (x : VR h) : tr 1 x = (dim h x : ℂ) := by
  simp [tr_apply, dim_apply, trW_one]
@[simp] theorem tr_twist (χ : Weil h →* ℂˣ) (hχ : IsSmooth χ) (τ : Weil h) (x : VR h) :
    tr τ (twist χ hχ x) = χ τ * tr τ x := by
  rw [eq_sum_irr x]
  simp only [map_sum, map_smul, twist_irr, tr_irr, IrrW.twist, trW_lpTwist, Finset.mul_sum,
    mul_smul_comm]
theorem tr_tw (s : ℂ) (τ : Weil h) (x : VR h) :
    tr τ (tw s x) = ((normV w : ℕ) : ℂ) ^ (s * deg τ) * tr τ x := by
  rw [tw, tr_twist, absChar_apply]
theorem tr_tw_of_mem_frobCoset (s : ℂ) {r : ℕ} {τ : Weil h} (hτ : τ ∈ frobCoset h r) (x : VR h) :
    tr τ (tw s x) = ((normV w : ℕ) : ℂ) ^ (-(r * s)) * tr τ x := by
  rw [tw, tr_twist, absChar_of_mem_frobCoset s hτ]
theorem ext_tr {x y : VR h} (H : ∀ τ, tr τ x = tr τ y) : x = y := by
  rw [← sub_eq_zero]
  have h0 : ∀ τ, tr τ (x - y) = 0 := fun τ => by rw [map_sub, H, sub_self]
  generalize x - y = u at h0
  have := linearIndependent_iff'.1 (linearIndependent_trW (h := h)) u.support (fun z => (u z : ℂ))
    (funext fun τ => by simpa [tr_apply, Finset.sum_apply] using h0 τ)
  ext z
  by_contra hz
  exact hz (by exact_mod_cast this z (Finsupp.mem_support_iff.2 hz))
@[simp] theorem dim_twist (χ : Weil h →* ℂˣ) (hχ : IsSmooth χ) (x : VR h) :
    dim h (twist χ hχ x) = dim h x := by
  have := tr_twist χ hχ 1 x
  rw [tr_one, tr_one, map_one, Units.val_one, one_mul] at this
  exact_mod_cast this
@[simp] theorem dim_tw (s : ℂ) (x : VR h) : dim h (tw s x) = dim h x := dim_twist _ _ x
@[simp] theorem tw_zero (x : VR h) : tw 0 x = x := ext_tr fun τ => by simp [tr_tw]
theorem exists_list_tr (x : WD h) :
    ∃ l : List (IrrW h), ∀ τ, tr τ (l.map irr).sum = trW x τ := by
  induction x using WD.ind with
  | hP n a =>
    obtain ⟨L, hL, hsum⟩ := IrrDecomp.exists_irr_list _ _
      (wdOfRep a.ρ a.smooth (WDRep.isSemisimpleRepresentation_rho E Ω A w h n a)) rfl rfl
    refine ⟨L.attach.map fun z => ⟨z.1, hL z.1 z.2⟩, fun τ => ?_⟩
    have h1 := congrArg (fun y => trW y τ) hsum
    simp only [trW_mk, wdOfRep_ρ, trW_sumList] at h1
    rw [trW_mk, h1, map_list_sum, List.map_map, List.map_map]
    conv_rhs => rw [← List.attach_map_subtype_val L, List.map_map]
    congr 1
    exact List.map_congr_left fun z _ => by simp
def ofWD (x : WD h) : VR h := ((exists_list_tr x).choose.map irr).sum
def ofRep (ρ : Representation ℂ (Weil h) V) (hρ : IsSmooth ρ)
    (hss : ρ.IsSemisimpleRepresentation) : VR h := ofWD (WD.mk (wdOfRep ρ hρ hss))
variable (h) in

def IsGenuine (n : ℕ) (x : VR h) : Prop :=
  ∃ (ρ : Representation ℂ (Weil h) (Fin n → ℂ)) (hρ : IsSmooth ρ)
    (hss : ρ.IsSemisimpleRepresentation), ofRep ρ hρ hss = x
def ofChar (χ : Weil h →* ℂˣ) (hχ : IsSmooth χ) : VR h := irr (IrrW.ofChar χ hχ)
variable (h) in

def triv : VR h := ofChar 1 (IsSmooth.of_trivial fun _ => rfl)
example : tr (frob h)⁻¹ (tw 1 (triv h)) = ((normV w : ℕ) : ℂ)⁻¹ := by
  rw [tr_tw_of_mem_frobCoset (r := 1) 1 (by simp)]
  simp [Complex.cpow_neg_one, triv, ofChar, tr, irr, IrrW.ofChar]
example : (1 / 2 : ℚ) • triv h ∈ posCone h ∧ dim h ((1 / 2 : ℚ) • triv h) = 1 / 2 ∧
    (1 / 2 : ℚ) • triv h ∉ intLattice h := by
  refine ⟨fun z => mul_nonneg (by norm_num) (irr_mem_posCone _ z), by simp [triv, ofChar, dim, irr, IrrW.ofChar, WD.lpOfChar], fun H => ?_⟩
  obtain ⟨m, hm⟩ := H (IrrW.ofChar 1 (IsSmooth.of_trivial fun _ => rfl))
  have h1 : (1 : ℚ) = 2 * m := by
    rw [← hm]; simp [triv, ofChar, irr]
  have h2 : (1 : ℤ) = 2 * m := by exact_mod_cast h1
  omega
example : dim h (ofWD (WD.lpSp h 2)) = 2 := by
  have e : tr (1 : Weil h) (ofWD (WD.lpSp h 2)) = trW (WD.lpSp h 2) (1 : Weil h) :=
    (exists_list_tr (WD.lpSp h 2)).choose_spec 1
  rw [tr_one, trW_one, WD.lpDim_lpSp] at e
  exact_mod_cast e
example (r : ℕ) : frob h ∉ frobCoset h r := by
  rw [mem_frobCoset, deg_frob]; omega
end VR
end GlobalTheory.VWeil


