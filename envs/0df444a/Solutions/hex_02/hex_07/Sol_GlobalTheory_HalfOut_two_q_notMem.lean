-- Prove2me | solution 1 for GlobalTheory.HalfOut.two_q_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-14T05:31:36.857647+00:00
-- url     : https://prove2.me/submissions/936a45f7-1f59-48d8-bedd-d5b9e48b3519

import Mathlib
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallFacts
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_71.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCompletedGridArrowLatticeIffIntegralFrameMatr
import Definitions.hex_57.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HostIdealUnitAtPlacesPrimeToLevel
import Definitions.hex_47.hex_db.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsValuationOneElementAtGridPlaces
import Definitions.hex_8f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryVectorDecompositionEqZero
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Definitions.hex_99.hex_0f.Def_GroundTheory_GlobalFields_TateThesis_AdelePoisson
import Definitions.hex_cf.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SelfDualModulusShiftHalfMemCompletedModulusHom
import Theorems.hex_b9.hex_64.Thm_GlobalTheory_HalfOut_ne_of_mod_eq_one
import Theorems.hex_d2.hex_27.Thm_GlobalTheory_HalfOut_coprime_two_q
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_22.hex_c0.Thm_Formalism_ELL_EulerSeries_Agree_mul_right
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_1f.hex_b4.Thm_Formalism_FourierDecayAlt_P_A6x4_small
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_1f.hex_74.Thm_Formalism_FourierDecayAlt_P_A6x7_small
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_1c.hex_e0.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_MemM_mul_right
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_b2.hex_0c.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_small
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_6c.hex_70.Thm_Formalism_NormUnitaryCountingLemmas_WeightCompositions_mem_S0_of_sum_eq
import Theorems.hex_b0.hex_ad.Thm_GlobalTheory_AAUnit_natCast_notMem_of_coprime
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_43.hex_ba.Thm_GlobalTheory_ChiGrid_Places_mem_S0_of_sum_eq
import Theorems.hex_38.hex_e4.Thm_GlobalTheory_ChiGrid_Places_under_w
import Theorems.hex_6e.hex_a6.Thm_GlobalTheory_ChiGrid_S1_mem_OmF
import Theorems.hex_10.hex_b6.Thm_GlobalTheory_ChiGrid_leastSplitAuxiliaryPrimeThetaChain_spec
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_c9.hex_4d.Thm_GlobalTheory_EX_PairWin_one_lt
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_5e.hex_0d.Thm_GlobalTheory_FunObj_GivenAdm_CongM_mul_right
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_60.hex_05.Thm_GlobalTheory_Grow_IsQuotIntL1_mul_right
import Theorems.hex_a1.hex_16.Thm_GlobalTheory_Grow_RapidDec_mul_right
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_cd.hex_7c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TwistCoverDesign_IsCoverHalf_dvd
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_b5.hex_38.Thm_GlobalTheory_KeyLemmaTwo_key
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_63.hex_ec.Thm_GlobalTheory_Mem_Pre_g_cond
import Theorems.hex_18.hex_d1.Thm_GlobalTheory_Mem_Th_AdmE_mul_right
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_UnfoldRat_unfold
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_c4.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_small
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_bb.hex_c3.Thm_UpperTheory_Small_not_mem_of_mod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
open GlobalTheory GlobalTheory.HalfOut
open Formalism.L2.DIV GlobalTheory.StdFrames ValuativeRel
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
namespace GlobalTheory.HalfOut
theorem _root_.solution (hO : OffQ D) (G : GridData L sc) {w : Pl D.host.E} (hw : w ∈ G.pl.W0) :
    ((D.host.QS * D.host.q : ℕ) : 𝓞 D.host.E) ∉ w.asIdeal := by
  classical
  obtain ⟨v, hv, rfl⟩ : ∃ v ∈ G.pl.S0, G.pl.w v = w := by
    unfold Places.W0 at hw
    convert Finset.mem_image.1 hw
  have hoff : ∀ p : ℕ, p.Prime → Nat.Coprime p (D.host.QS * D.host.q) → p ∉ D.host.small ∧ p ≠ D.host.q := fun p hp hc =>
    ⟨fun hs => (Nat.Prime.coprime_iff_not_dvd hp).1 hc ((Nat.dvd_of_mem_primeFactors hs).mul_right _),
      fun e => (Nat.Prime.coprime_iff_not_dvd hp).1 hc (e ▸ dvd_mul_left _ _)⟩
  have hN : 1 < D.host.QS * D.host.q * D.host.d :=
    lt_of_lt_of_le D.host.hyp.2.1.one_lt (Nat.le_mul_of_pos_left _ (Nat.mul_pos D.host.QS_pos D.host.hyp.1.pos))
  have hq : D.host.q ∣ D.host.QS * D.host.q * D.host.d := Dvd.dvd.mul_right (dvd_mul_left _ _) _
  have hq1 : 1 < D.host.q := D.host.hyp.1.one_lt
  have key : ∃ p : ℕ, p.Prime ∧ p ∉ D.host.small ∧ p ≠ D.host.q ∧ ((p : ℕ) : 𝓞 D.host.F) ∈ v.asIdeal := by
    rcases G.pl.mem_S0_of_sum_eq.1 hv with rfl | hv1
    · have h0 := (GlobalTheory.ChiGrid.leastSplitAuxiliaryPrimeThetaChain_spec D).2.1
      exact ⟨_, (GlobalTheory.ChiGrid.leastSplitAuxiliaryPrimeThetaChain_spec D).1, UpperTheory.Small.not_mem_of_mod D.host (by
          have h1 := Nat.mod_mod_of_dvd (q0 D) (dvd_mul_left (D.host.QS * D.host.q * D.host.d) (Formalism.MainNotions.rPrAv D))
          exact h1.symm.trans ((congrArg (· % (D.host.QS * D.host.q * D.host.d)) h0).trans (Nat.mod_eq_of_lt hN))),
        ne_of_mod_eq_one h0 (dvd_trans hq (dvd_mul_left _ _)) hq1, G.pl.basePlace_over_qZero⟩
    · rcases (GlobalTheory.ChiGrid.S1_mem_OmF D).1 hv1 with h | h | h | h
      · exact ⟨_, D.host.g_prime 0, UpperTheory.Small.not_mem_of_mod D.host (D.ntypes.g_cond 0),
          ne_of_mod_eq_one (D.ntypes.g_cond 0) hq hq1, h⟩
      · exact ⟨_, D.host.g_prime 1, UpperTheory.Small.not_mem_of_mod D.host (D.ntypes.g_cond 1),
          ne_of_mod_eq_one (D.ntypes.g_cond 1) hq hq1, h⟩
      · exact ⟨_, D.host.pde_prime, (hoff _ D.host.pde_prime hO.1).1, (hoff _ D.host.pde_prime hO.1).2, h⟩
      · exact ⟨_, D.host.pde'_prime, (hoff _ D.host.pde'_prime hO.2).1, (hoff _ D.host.pde'_prime hO.2).2, h⟩
  obtain ⟨p, hp, hp2, hpq, hpv⟩ := key
  have hpw : ((p : ℕ) : 𝓞 D.host.E) ∈ (G.pl.w v).asIdeal := by
    rw [← G.pl.under_w hv] at hpv
    change algebraMap (𝓞 D.host.F) (𝓞 D.host.E) _ ∈ (G.pl.w v).asIdeal at hpv
    rwa [map_natCast] at hpv
  exact GlobalTheory.AAUnit.natCast_notMem_of_coprime _ (coprime_two_q hp hp2 hpq) hpw
end GlobalTheory.HalfOut
