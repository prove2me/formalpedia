-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.char_poly_restriction_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:34:07.917723+00:00
-- url     : https://prove2.me/submissions/951ab907-8d7a-41b7-b1b6-b47328220eb6

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_61.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FontaineParameterInvariantUnderConjugation
import Definitions.hex_c9.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PstAndWdAtOfIsRegAlg_127de3d2cd85db43
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_74.hex_58.Def_Development_WeilBound_CoreStatements_PublishedTheorems_FiniteGLInvariants_AffineLieInvariants_Imports
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_cc.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_CharPolyRestriction
import Theorems.hex_88.hex_6f.Thm_PositivityTheory_Pf1_CLGD_K_CharPolyRestriction_natCast_mem_iff
import Theorems.hex_3b.hex_1e.Thm_PositivityTheory_Pf1_CLGD_K_CharPolyRestriction_natCast_not_mem
import Theorems.hex_2a.hex_8d.Thm_PositivityTheory_Pf1_CLGD_K_CharPolyRestriction_charPol_res
import Theorems.hex_3f.hex_bb.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_away
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_35.hex_3f.Thm_CuspFormAutomorphicBounds_automorphicFormsFiniteGL
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_7f.hex_fb.Thm_Formalism_IndefR_FWT_RhoIs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_27.hex_07.Thm_Formalism_IndefR_NX_IsThOf_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_c8.hex_64.Thm_Formalism_L2_NC_HC_At_unique
import Theorems.hex_ca.hex_b4.Thm_Formalism_MainNotions_FormalGroupSystem_NumCmp_k5
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_comp
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_9b.hex_79.Thm_GlobalTheory_AevalTotalDegreeLinear_main
import Theorems.hex_77.hex_b2.Thm_GlobalTheory_CMVal_ExpAt_unique
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_unique
import Theorems.hex_bf.hex_2a.Thm_GlobalTheory_CMVal_IsLatSum_unique
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_CMVal_IsToricSum_unique
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_4b.hex_b0.Thm_GlobalTheory_Chain_LiftReg_Tame_comp
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_3a.hex_ea.Thm_GlobalTheory_ClosedFibreTerm_main
import Theorems.hex_a4.hex_ad.Thm_GlobalTheory_ConjGal_main
import Theorems.hex_31.hex_0c.Thm_GlobalTheory_Cont_CoeffAt_unique
import Theorems.hex_d9.hex_30.Thm_GlobalTheory_Cont_HolValueAt_unique
import Theorems.hex_16.hex_d7.Thm_GlobalTheory_Cont_ValueAt_unique
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_2b.hex_e4.Thm_GlobalTheory_CuspRep_CG_HasSat_unique
import Theorems.hex_42.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_unique
import Theorems.hex_82.hex_92.Thm_GlobalTheory_CuspRep_CuspidalL2GL_IsFinitePartOf_unique
import Theorems.hex_1a.hex_ab.Thm_GlobalTheory_CuspRep_LocEx_exists_isLocComp
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_Dec_IsFdegG_unique
import Theorems.hex_cf.hex_0b.Thm_GlobalTheory_Dec_IsOpOf_unique
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_3d.hex_38.Thm_GlobalTheory_Eis_EisCoeffAt_unique
import Theorems.hex_1e.hex_9b.Thm_GlobalTheory_Eis_EisValueAt_unique
import Theorems.hex_5e.hex_d4.Thm_GlobalTheory_Eis_ZetaCoeffAt_unique
import Theorems.hex_65.hex_b6.Thm_GlobalTheory_Eis_ZetaValueAt_unique
import Theorems.hex_f8.hex_bb.Thm_GlobalTheory_EmbExt_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_ec.hex_f1.Thm_GlobalTheory_FJZero_main
import Theorems.hex_ed.hex_d6.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_hw
import Theorems.hex_cf.hex_d3.Thm_GlobalTheory_FiltrationEquivalenceRelation_main
import Theorems.hex_ae.hex_0e.Thm_GlobalTheory_FinWeilForm_unique
import Theorems.hex_b0.hex_c5.Thm_GlobalTheory_FinWeilO_IsLatRep_cont
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FiniteFlatKilled_main
import Theorems.hex_f8.hex_c1.Thm_GlobalTheory_FockAnalytic_OneStep_comp
import Theorems.hex_75.hex_73.Thm_GlobalTheory_FramedBaseChange_unique
import Theorems.hex_5f.hex_27.Thm_GlobalTheory_FunObj_IsSquareConst_unique
import Theorems.hex_d1.hex_f7.Thm_GlobalTheory_GO_PlTie_WtEq_unique
import Theorems.hex_48.hex_4b.Thm_GlobalTheory_GalOfCusp_IsGalRepOf_isPstAt
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_7a.hex_d9.Thm_GlobalTheory_GermDiv_main
import Theorems.hex_53.hex_ff.Thm_GlobalTheory_Grid_InCosetOf_unique
import Theorems.hex_d2.hex_90.Thm_GlobalTheory_Grow_IsQuotIntL1_unique
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_b9.hex_18.Thm_GlobalTheory_HeckeGal_IsLAdicOf_unique
import Theorems.hex_b7.hex_4c.Thm_GlobalTheory_IdemModTwo_SplitAt_unique
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_4f.hex_41.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FactorSeriesSupport_IsPowLabel_unique
import Theorems.hex_cb.hex_ad.Thm_GlobalTheory_IndefiniteRowSideFullHecke_VolumePerpendicular_IsVol_unique
import Theorems.hex_dd.hex_c0.Thm_GlobalTheory_IntegerScalarIntegral_main
import Theorems.hex_43.hex_2e.Thm_GlobalTheory_IntegerShiftSingle_main
import Theorems.hex_6d.hex_18.Thm_GlobalTheory_IntegralCoord_main
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_IntegralExpansionLocal_main
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_40.hex_42.Thm_GlobalTheory_IntegralMultiple_main
import Theorems.hex_02.hex_8f.Thm_GlobalTheory_IntegralMultiples_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
import Theorems.hex_b6.hex_71.Thm_GlobalTheory_JointHarm_ShapeData_unique
import Theorems.hex_a3.hex_2c.Thm_GlobalTheory_LFun_HasSatGL_unique
import Theorems.hex_f6.hex_57.Thm_GlobalTheory_LFun_IsCont_unique
import Theorems.hex_25.hex_08.Thm_GlobalTheory_LFun_IsSatVecGL_unique
import Theorems.hex_a1.hex_9e.Thm_GlobalTheory_LGrp_HasGJValue_unique
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_LGrp_HasGJ_unique
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_a1.hex_0c.Thm_GlobalTheory_LevelOneIdeal_main
import Theorems.hex_52.hex_17.Thm_GlobalTheory_LocGL_IsCosocle_unique
import Theorems.hex_1d.hex_75.Thm_GlobalTheory_LocGL_IsLSeg_unique
import Theorems.hex_0c.hex_4f.Thm_GlobalTheory_LocGL_IsSocle_unique
import Theorems.hex_ac.hex_e8.Thm_GlobalTheory_LocGL_IsZSeg_unique
import Theorems.hex_5d.hex_03.Thm_GlobalTheory_LocLanglands_HasExponent_unique
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_49.hex_c9.Thm_GlobalTheory_LowerTriangularMul_main
import Theorems.hex_18.hex_aa.Thm_GlobalTheory_MatrixEntryBound_main
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_MemLoc_CrisUnique_unique
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_e3.hex_c1.Thm_GlobalTheory_NatMulMem_main
import Theorems.hex_c6.hex_ba.Thm_GlobalTheory_OneRep_Repr_unique
import Theorems.hex_fe.hex_08.Thm_GlobalTheory_Orb_IsCharFn_unique
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8b.hex_6c.Thm_GlobalTheory_Orb_IsQuotMeasure_unique
import Theorems.hex_dc.hex_b0.Thm_GlobalTheory_OrbitGrowth_main
import Theorems.hex_4f.hex_d7.Thm_GlobalTheory_PolynomialCoeffEq_main
import Theorems.hex_6e.hex_fc.Thm_GlobalTheory_PowerTwoNormLowerBound_main
import Theorems.hex_c3.hex_b5.Thm_GlobalTheory_ProductLeftMaps_main
import Theorems.hex_c6.hex_38.Thm_GlobalTheory_PstConj_main
import Theorems.hex_3e.hex_4a.Thm_GlobalTheory_Pst_IsInduced_unique
import Theorems.hex_54.hex_7e.Thm_GlobalTheory_Pst_IsModel_unique
import Theorems.hex_44.hex_8a.Thm_GlobalTheory_Published_DeRhamPotSemistable_isPstAt
import Theorems.hex_14.hex_32.Thm_GlobalTheory_Published_FlathFactorisation_unique
import Theorems.hex_e8.hex_70.Thm_GlobalTheory_Published_GaloisRepOfPolarizedCuspidal_of_isCsd
import Theorems.hex_4f.hex_e3.Thm_GlobalTheory_Published_IsArtinMap_unique
import Theorems.hex_da.hex_be.Thm_GlobalTheory_Published_IsHilbertClassField_unique
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_94.hex_82.Thm_GlobalTheory_PullIntegral_main
import Theorems.hex_e2.hex_49.Thm_GlobalTheory_RatAut_IsScalar_unique
import Theorems.hex_1a.hex_31.Thm_GlobalTheory_RealInd_IsIndModel_unique
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_RestrMeas_IsHaarProd_unique
import Theorems.hex_8a.hex_d7.Thm_GlobalTheory_RootsOfUnityInjectiveInertiaEigenvalues_main
import Theorems.hex_0a.hex_f3.Thm_GlobalTheory_SecGlue_Can_unique
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_06.hex_f0.Thm_GlobalTheory_SmVec_GelfScalar_LinAdjOn_comp
import Theorems.hex_9e.hex_ae.Thm_GlobalTheory_SmallIntegerVanishing_main
import Theorems.hex_24.hex_34.Thm_GlobalTheory_SmoothForms_SecondKind_main
import Theorems.hex_6d.hex_df.Thm_GlobalTheory_SpanQuotientTensor_main
import Theorems.hex_6b.hex_5e.Thm_GlobalTheory_SqZero_IsLieBasisOver_away
import Theorems.hex_18.hex_9c.Thm_GlobalTheory_StepData_IsColChar_unique
import Theorems.hex_62.hex_cc.Thm_GlobalTheory_SublatticeFacts_main
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_9e.hex_c5.Thm_GlobalTheory_TorusUnit_IsCharNear_unique
import Theorems.hex_17.hex_5c.Thm_GlobalTheory_TwistBC_main
import Theorems.hex_a5.hex_bb.Thm_GlobalTheory_TypeSum_IsAvg_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_7f.hex_54.Thm_GlobalTheory_UU_TorusCompat_unique
import Theorems.hex_b1.hex_96.Thm_GlobalTheory_UnRep_StdInhab_main
import Theorems.hex_c6.hex_7a.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_unique
import Theorems.hex_f0.hex_c7.Thm_GlobalTheory_VectorInclusion_main
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_c0.hex_0b.Thm_GlobalTheory_WeilDeligne_IsWDOf_of_conj
import Theorems.hex_4e.hex_57.Thm_GlobalTheory_WeilM_IsTilde_unique
import Theorems.hex_06.hex_21.Thm_GlobalTheory_nonempty_padicAlgCl_ringEquiv_complex
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_55.hex_a3.Thm_P2M_GlobalTheory_ExistsNatMulIsIntegral__main_38cfb947c5e1
import Theorems.hex_41.hex_5e.Thm_PI_IntAdCpctOpenWork_main
import Theorems.hex_00.hex_f7.Thm_PI_LocGlobInclWork_main
import Theorems.hex_d7.hex_d1.Thm_PI_UnitaryGroupMassFormula_UnipVal_Main_natCast_mem_iff
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_e5.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_I2_IsU_unique
import Theorems.hex_36.hex_13.Thm_ReciprocityTheory_L2DbarEstimates_C_reg
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_23.hex_0d.Thm_ReciprocityTheory_L2DbarEstimates_I_fixed
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K
open CharPolyRestriction
namespace PositivityTheory.Pf1.CLGD.K
theorem _root_.solution : IwahoriLocalGlobal := by
  intro hG hB hL _k2c hCL k5 k6 k7 E Ω _ _ _ _ _ _ l _ ι a ha π hc hr r wt HT H P AI hT w hw A h O _ _ _ Bw hj σ hσ rc hrc U hU hU1
  obtain ⟨T⟩ := hT
  obtain ⟨Y, P', w', h', hrange, -, hLift⟩ := hCL E Ω a ha π hc hr A w h U hU

  obtain ⟨l', hl'ge, hl'p⟩ := Nat.exists_infinite_primes (l + 1)
  have : Fact l'.Prime := ⟨hl'p⟩
  have hne : l' ≠ l := by omega
  obtain ⟨ι'⟩ : Nonempty (Qbar l' ≃+* ℂ) := GlobalTheory.nonempty_padicAlgCl_ringEquiv_complex l'
  have hlw : ((l : ℕ) : 𝓞 E) ∈ w.asIdeal := hw
  have hl'w : ((l' : ℕ) : 𝓞 E) ∉ w.asIdeal := natCast_not_mem w (Fact.out) hl'p hne hlw
  have hl'w' : ((l' : ℕ) : 𝓞 Y.M) ∉ w'.asIdeal := by
    rw [natCast_mem_iff h', ← natCast_mem_iff h]
    exact hl'w

  obtain ⟨r1, wt1, HT1, H1⟩ := GlobalTheory.Published.GaloisRepOfPolarizedCuspidal.of_isCsd hG Ω ι' ha hr hc
  obtain ⟨r1', wt1', HT1', H1'⟩ := GlobalTheory.Published.GaloisRepOfPolarizedCuspidal.of_isCsd hG Ω ι' ha hLift.reg hLift.csd
  obtain ⟨p1, hp1⟩ := hLift.res l' ι' r1 wt1 HT1 r1' wt1' HT1' H1 H1'

  obtain ⟨σ', hσ', -⟩ := GlobalTheory.CuspRep.LocEx.exists_isLocComp CuspFormAutomorphicBounds.automorphicFormsFiniteGL Y.M a P' w'
  obtain ⟨rc', hrc', -⟩ := hL.1 Y.M Ω A w' h'

  have hx : IsWDOf ι' r1 (rc (algNorm σ)) := H1.away w hl'w A h rc hrc σ hσ
  have hres : IsWDOf ι' (r1.comp (resG E (E' := Y.M))) (WD.res h h' (rc (algNorm σ))) :=
    k5 E Ω Y l' a ι' r1 H1.cont A w h w' h' hl'w _ hx
  have hres' : IsWDOf ι' r1' (WD.res h h' (rc (algNorm σ))) :=
    IsWDOf.of_conj hl'w' p1 (fun g => by rw [MonoidHom.comp_apply, hp1 g, inv_mul_cancel_right]) hres
  have hx' : IsWDOf ι' r1' (rc' (algNorm σ')) := H1'.away w' hl'w' A h' rc' hrc' σ' hσ'
  have heq : rc' (algNorm σ') = WD.res h h' (rc (algNorm σ)) := IsWDOf.unique hl'w' hx' hres'

  have hfix : PRep.fixed σ'.ρ (SmGL.iwahori (w'.adicCompletion Y.M) (Fin a)) ≠ ⊥ := by
    refine k7 Y.M Ω A w' h' rc' hrc' a σ' fun t ht => ?_
    rw [heq, charPol_res]
    refine hU1 _ ?_ ?_
    · rw [← hrange]
      exact ⟨t, rfl⟩
    · rw [deg_resW, ht, mul_zero]

  obtain ⟨r2, wt2, HT2, H2⟩ := GlobalTheory.Published.GaloisRepOfPolarizedCuspidal.of_isCsd hG Ω ι ha hLift.reg hLift.csd
  obtain ⟨p2, hp2⟩ := hLift.res l ι r wt HT r2 wt2 HT2 H H2
  have hpst : IsPstAt P Bw (r.comp (Dec (F := E) A).subtype) := H.isPstAt hB T h Bw hj
  obtain ⟨O', _, _, _, Bw', hj', hpst', h6⟩ := k6 E Ω Y l a ι r H.cont P AI ⟨T⟩ A w h w' h' O Bw hj hpst
  obtain ⟨-, hconj⟩ := GlobalTheory.PstConj.main Y.M Ω l ι a P AI ⟨T⟩ w' A h' O' Bw' hj'
    ((r.comp (resG E (E' := Y.M))).comp (Dec (F := Y.M) A).subtype) (r2.comp (Dec (F := Y.M) A).subtype) p2
    (fun g => hp2 g) hpst'
  have hiw := ((H2.above P AI ⟨T⟩ w' A h' O' Bw' hj').iwahori σ' hσ' hfix).2 rc' hrc'
  refine ⟨Y, w', h', hrange, ?_⟩
  rw [← h6, ← hconj, hiw, heq]
end PositivityTheory.Pf1.CLGD.K
