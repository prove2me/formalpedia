-- Prove2me | solution 1 for GlobalTheory.DetHT.AnyLev.anyLev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T07:14:56.414267+00:00
-- url     : https://prove2.me/submissions/7b02247c-5fa6-436f-8e43-67fcd2c48e32

import Mathlib
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_8a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateConstantEverywhere
import Definitions.hex_66.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanExistenceEverywhere
import Definitions.hex_4f.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLawsOfSignature
import Definitions.hex_3d.hex_82.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FnAlgClosedOfFixedPoints
import Definitions.hex_61.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntFrBelow
import Definitions.hex_7d.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestValueEqConstMulReadingSecZ
import Definitions.hex_be.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliSchemeLevelMapsHeckePoints
import Definitions.hex_f5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevel
import Definitions.hex_0d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LevelOfSplitAndLevelCoeffExist
import Definitions.hex_19.hex_db.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FieldTwistConditions
import Definitions.hex_6e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoveringHypAnyLevel
import Theorems.hex_9d.hex_23.Thm_GlobalTheory_DetHT_AnyLev_at_one
import Theorems.hex_df.hex_fb.Thm_GlobalTheory_DetHT_AnyLev_pullRule_mem_secZ
import Theorems.hex_8b.hex_5e.Thm_GlobalTheory_DetHT_AnyLev_htValOn_down
import Theorems.hex_54.hex_40.Thm_Formalism_CyclotomicNorms_CycleTypeFiniteOrder_pow_mem
import Theorems.hex_a6.hex_4f.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_pow_mem
import Theorems.hex_d3.hex_68.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_pow_mem
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_af.hex_02.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_pow_mem
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_d9.hex_d5.Thm_Formalism_GM_DimensionMonotonicity_GlW_pow_mem
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_e8.hex_9f.Thm_Formalism_L2_Pj_LocFldPf_isAdicComplete
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_df.hex_bd.Thm_GlobalTheory_ClsVal_Cmp_eq_incl
import Theorems.hex_40.hex_e9.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_continuousOn
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_79.hex_d3.Thm_GlobalTheory_FrobInj_pow_mem
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_40.hex_c8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ConjugatePlaceEigen_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_14.hex_f9.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FieldTwistConditions_curveOver_of_mul
import Theorems.hex_7f.hex_f5.Thm_GlobalTheory_IsLogBounded_conj
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_IsPolynomialFunction_continuous
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_fa.hex_4b.Thm_GlobalTheory_KeyUnitModels_IsMul_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_83.hex_0a.Thm_GlobalTheory_LocM_SameFlag_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_4c.hex_30.Thm_GlobalTheory_Models_RankZero_KA_le_of_eq_one
import Theorems.hex_d4.hex_cf.Thm_GlobalTheory_Moduli_moduli_scheme_exists
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_72.hex_25.Thm_GlobalTheory_RealWeil_IsHeis_continuous
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f7.hex_8d.Thm_GlobalTheory_ShFam_Hor_Mark_Marks_trans
import Theorems.hex_36.hex_81.Thm_GlobalTheory_ShFam_IsHodgeFrame_conj
import Theorems.hex_1d.hex_b4.Thm_GlobalTheory_ShFam_KeySec_pow_mem
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_69.hex_85.Thm_GlobalTheory_TrueGeo_ExtConj_conj
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9f.hex_23.Thm_GlobalTheory_Up_FreeBall_le
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_52.hex_1e.Thm_GlobalTheory_isoTransvection_conj
import Theorems.hex_e2.hex_ca.Thm_GlobalTheory_moduliScheme_levelMaps_heckePoints
import Theorems.hex_bf.hex_a8.Thm_P2M_Formalism_BasicNotions_Examples__GatR_isAdicComplete_e5d83f2ed8a2
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open scoped NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory GlobalTheory.DetHT GlobalTheory.DetHT.AnyLev
namespace GlobalTheory.DetHT.AnyLev
theorem _root_.solution (hP : GlobalTheory.CovTop.Hypotheses2) : AnyLevSt := by
  intro E _ _ _ H Dw l Xo c hpq hg h1 hC Zc τ
  let l₀ : Level H := { l with A := 1, A_pos := Nat.one_pos }
  have hd : l₀.Dvd l := ⟨dvd_rfl, le_rfl, one_dvd _⟩
  have hM : l₀.M' ∣ l.M' := Nat.lcm_dvd (Nat.dvd_lcm_left _ _) (one_dvd _)
  have hK : KA l₀ ≤ KA l := GlobalTheory.Models.RankZero.KA_le_of_eq_one rfl l
  have hpos : 0 < l.M' := GlobalTheory.LevelExist.M'_pos l
  let c₀ : Coeff l₀ :=
    { F := c.F
      fin := c.fin
      conj := c.conj
      zeta_mem := by
        obtain ⟨e, he⟩ := GlobalTheory.LevelExist.zeta_eq_pow_of_dvd hpos hM
        rw [he]
        exact pow_mem c.zeta_mem e
      le := hK.trans c.le }
  have hC₀ : GlobalTheory.CompRat.CurveOver H c₀.F l₀.M' := by
    obtain ⟨k, hk⟩ := hM
    refine GlobalTheory.IndefiniteRowSideFullHecke.FieldTwistConditions.curveOver_of_mul (k := k) ?_ (hk ▸ hC)
    rintro rfl
    omega
  obtain ⟨Xo₀⟩ := GlobalTheory.Moduli.moduli_scheme_exists E H Dw l₀ hpq
  obtain ⟨r, jK, m, hj, hr, -, -, -, hcF⟩ := (GlobalTheory.moduliScheme_levelMaps_heckePoints.2 E H Dw hpq).1 l₀ l Xo₀ Xo hd
  obtain ⟨rF, e₁, e₂, -⟩ := hcF c₀ c rfl
  let d : DeltaDat Xo₀ c₀ 0 := ⟨1, ⊤, l, Xo, c, rfl, r, m, fun _ _ _ _ => 0, 0, 0⟩
  have hO : GlobalTheory.ClsVal.Cmp.OverBase d := fun h => by
    rw [← GlobalTheory.ClsVal.Cmp.eq_incl h jK hj]
    exact hr
  obtain ⟨Z₀, hZ₀, hZ⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
    (Zc.2.1.image rF rF.continuous.continuousOn)
  obtain ⟨f, hf, hρ⟩ := at_one hP E H Dw l₀ Xo₀ c₀ hpq rfl hg h1 hC₀ ⟨Z₀, hZ₀⟩ τ
  refine ⟨GlobalTheory.CovPull.pullRule d f, pullRule_mem_secZ d hO hK hf, fun la => ?_⟩
  obtain ⟨ρ, hρ⟩ := hρ la
  refine ⟨ρ, fun w hw => ?_⟩
  obtain ⟨w₀, hw₀, e⟩ := htValOn_down d hO hK rF e₁ e₂ (Z₂ := Zc) (Z := ⟨Z₀, hZ₀⟩) hZ (la₂ := la) (la := la)
    (fun _ => rfl) hf.1 w hw
  exact e.trans (hρ w₀ hw₀)
end GlobalTheory.DetHT.AnyLev
