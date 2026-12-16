-- Prove2me | solution 1 for GlobalTheory.RefSum.LowP.thRule_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:30:31.844476+00:00
-- url     : https://prove2.me/submissions/186e0f53-d30f-4c1f-9bcf-4e22e7aa6037

import Mathlib
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PolyBetween
import Definitions.hex_ab.hex_8e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LocalValuationColumns
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_f4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicValueGeLocalDepthPrimeToPStatement
import Definitions.hex_6d.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ThetaGeneratorPlaceValuationBound
import Definitions.hex_99.hex_29.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ShortBoundOfTrivAt
import Definitions.hex_86.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_EigRamHelp
import Definitions.hex_33.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThRuleLower
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_16.hex_64.Thm_Formalism_L2_Pj_nval_bc
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_9a.hex_14.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b1
import Theorems.hex_17.hex_53.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b2
import Theorems.hex_a8.hex_7f.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b3
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_ne_zero
import Theorems.hex_1c.hex_54.Thm_GlobalTheory_ArcPull_IsArcBase_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_13.hex_76.Thm_GlobalTheory_CoeffRings_isUnit_of_coprime
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_0d.hex_d7.Thm_GlobalTheory_HasLogGrowth_comp
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_60.hex_dc.Thm_GlobalTheory_IsLogBoundedScalar_comp
import Theorems.hex_6c.hex_c9.Thm_GlobalTheory_IsLogBounded_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_54.hex_1b.Thm_GlobalTheory_PlaceInt_ShortTriv_isUnit_of_coprime
import Theorems.hex_c8.hex_a1.Thm_GlobalTheory_PlaceInt_ShortTriv_vV_natCast
import Theorems.hex_09.hex_76.Thm_GlobalTheory_PlaceInt_TermBound_nval_inv_pow_mul
import Theorems.hex_6c.hex_70.Thm_GlobalTheory_PlaceInt_hv_linear
import Theorems.hex_2d.hex_af.Thm_GlobalTheory_PlaceInt_uu_through_moves
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_f0.hex_39.Thm_GlobalTheory_RatData_exists_thetaVal_data
import Theorems.hex_c3.hex_6e.Thm_GlobalTheory_RefSum_HalfSplit_symm
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_82.hex_6d.Thm_GlobalTheory_T_harmonic_value_ge_local_depth_prime_to_p
import Theorems.hex_f6.hex_ab.Thm_GlobalTheory_T_thetaRule_value_integral_framed_point_extension_field
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_14.hex_64.Thm_GlobalTheory_ThetaBound_Prep_exists_good_chart_allRat
import Theorems.hex_6a.hex_08.Thm_GlobalTheory_ThetaBound_killed_pow
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_0b.hex_c0.Thm_GlobalTheory_TorsFac_factorisation
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_d2.hex_cb.Thm_P2M_GlobalTheory_SecTie_Comparison__symm_78cd997e8c91
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_61.hex_92.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pf_ERam_vLa_pos
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.PGsh
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1
open GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.SlopeRec GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.RefSum GlobalTheory.FactorDepth GlobalTheory.CharDepth GlobalTheory.FGDepth GlobalTheory.PtTie GlobalTheory.PlaceInt
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory.ThetaBound
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory GlobalTheory.RefSum GlobalTheory.RefSum.LowP
set_option maxHeartbeats 1000000
namespace GlobalTheory.RefSum.LowP
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (nab : NabV Xo c), IsNab Xo c nab → ∀ (p : ℕ), p.Prime → ¬ p ∣ l.M → ∀ (la : PointsOfFlagModel.abelian₂ p c) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), ∀ P₁ ∈ harmA (Dw := Dw) c a n, ∀ A B : ℝ, PolyBetween Xo la P₁ A B → ∀ (x : Fin n → Dw.La) (f : Rul Xo c), IsThRule Xo c nab x P₁ f → ∀ (T : CDVR) (io : c.F →+* T.Fr) (e : ℕ), OverLa la.1 T.V io e → ∀ y : IntFr Xo c T io, y.IsAlg → (A : EReal) ≤ nval T.V (vV T.V (p : T.Fr)).toNat (evI y f) := by
  intro E _ _ _ H Dw l Xo c
  letI := H.starRing
  intro nab hnab p hp hpM la a n P₁ hP₁ A B hPB x f hf T io e ho y hy
  have hM0 : 0 < l.M := lt_of_lt_of_le (by norm_num) l.three_le
  obtain ⟨T', iT, r, y', C', ⟨hr, hiT, φ, hφ, hmap⟩, hfin, hgood, hrat⟩ :=
    Prep.exists_good_chart_allRat E H Dw l Xo c hnab.1 T io y hy (l.M ^ 2) (pow_pos hM0 2)
  have ho' := ho.bc iT hr hiT
  have hvp : 0 < vV T.V (p : T.Fr) := by
    have h1 := ho.2 (p : c.F)
    rw [map_natCast] at h1
    rw [h1]
    exact mul_pos (by exact_mod_cast ho.1) (ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf.ERam.vLa_pos la.1 p hp.ne_zero la.2)
  have hvp' : vV T'.V (p : T'.Fr) = (r : ℤ) * vV T.V (p : T.Fr) := by
    rw [← map_natCast iT p, hiT]
  obtain ⟨k₀, hk₀⟩ := Int.eq_ofNat_of_zero_le hvp.le
  have he' : (vV T'.V (p : T'.Fr)).toNat = r * (vV T.V (p : T.Fr)).toNat := by
    rw [hvp', hk₀, ← Nat.cast_mul, Int.toNat_natCast, Int.toNat_natCast]
  have hk0 : 0 < k₀ := by omega
  have he'pos : 0 < (vV T'.V (p : T'.Fr)).toNat := by
    rw [he', hk₀, Int.toNat_natCast]; exact Nat.mul_pos hr hk0
  have hu : IsUnit (l.M : T'.V) := by
    refine GlobalTheory.PlaceInt.ShortTriv.isUnit_of_coprime T' (ℓ := p)
      (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 hpM)) fun h => ?_
    have h2 := GlobalTheory.PlaceInt.ShortTriv.vV_natCast T' h
    rw [hvp', hk₀] at h2
    have : (0 : ℤ) < (r : ℤ) * (k₀ : ℤ) := by positivity
    omega
  rw [← nval_bc iT hr hiT ((vV T.V (p : T.Fr)).toNat), ← he']
  obtain ⟨n', j, -, -, a3⟩ := (GlobalTheory.TorsFac.factorisation E H Dw l Xo l.M p l.odd dvd_rfl hp).1 hpM
  letI := (iT.comp io).toAlgebra
  choose F hF using fun b : Fin n =>
    (RatData.exists_thetaVal_data E H Dw l Xo c T'.Fr y'.1).1 hrat (x b)
  have hev : iT (evI y f) = thExpr Xo c nab y'.1 P₁ F := by
    letI : Algebra T.Fr T'.Fr := iT.toAlgebra
    exact GlobalTheory.T.thetaRule_value_integral_framed_point_extension_field E H Dw l Xo c nab hnab T io y T'.Fr φ hφ y'.1 hmap a n x P₁ hP₁ F hF f hf
  have ht : ∀ b, ∃ t' : ptO Xo (xOf y') ⟶ Xo.univ.t.G, t' ^ (l.M ^ 2) = 1 ∧
      IsUUOver Xo.univ.t.G Xo.univ.t.PP l.M (sOf1 y') 1 t' (F b) := by
    intro b
    have h1 : levPt Xo y'.1.x (x b) ^ l.M = 1 := by
      obtain ⟨t', -, -, -, -, b1, b2, -⟩ := hF b
      rw [← b1, ← pow_mul, ← pow_two]
      exact (a3 _ t' (killed_pow Xo t' b2) ⟨2, b2⟩).1
    obtain ⟨t', -, b2, b3⟩ :=
      (uu_through_moves E H Dw l Xo T'.Fr (xOf y') l.M l.odd (sOf1 y')).2 _ _ (F b) h1 (hF b)
    exact ⟨t', (a3 _ t' (killed_pow Xo t' b2) ⟨2, b2⟩).1, b3⟩
  choose t' ht1 ht2 using ht
  have hρ : ∀ k, (A : EReal) ≤ nuLocOf C' (vV T'.V (p : T'.Fr)).toNat k (MvPolynomial.map (iT.comp io) P₁) :=
    fun k => (hPB T' (iT.comp io) (r * e) ho' y' hfin C' k).1
  have hb := GlobalTheory.T.harmonic_value_ge_local_depth_prime_to_p E H Dw l Xo c T' (iT.comp io) y' C' hgood nab hnab _ A a n he'pos P₁ hP₁ hρ l.M l.odd hu
    t' F (fun b => ⟨ht1 b, ht2 b⟩)
  have hh := (hv_linear E H Dw l Xo c hnab.1 nab hnab T'.Fr y'.1 n P₁).2.2 l.M F
  rw [← hh] at hb
  rw [hev, thExpr, map_inv₀, map_pow, map_natCast, GlobalTheory.PlaceInt.TermBound.nval_inv_pow_mul T' _ _ _ hu]
  exact hb
end GlobalTheory.RefSum.LowP
