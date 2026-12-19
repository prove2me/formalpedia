-- Prove2me | solution 1 for Ad3P.CuspidalityAtInfinity.isAut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T01:33:38.084339+00:00
-- url     : https://prove2.me/submissions/c644a409-eb6f-4ce3-babf-74217aa5938e

import Definitions.hex_67.hex_96.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_PropEG
import Definitions.hex_01.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_PCuspSSDB
import Definitions.hex_ca.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_CoeSmEqSymm
import Definitions.hex_8d.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_SphZero
import Definitions.hex_9e.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_SphDict
import Definitions.hex_b6.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_MemIffLocal
import Definitions.hex_a6.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_PsiLoc
import Definitions.hex_04.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_HolRep
import Definitions.hex_98.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CentralCharacters_QdetMemAdjSub
import Definitions.hex_03.hex_4f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_FinsumOfIntegral
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_a3.hex_05.Thm_Formalism_IndefR_Cx_CxCore_stable
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_03.hex_e1.Thm_Formalism_L2_SG_Pf_NcVal_TrW_one_mem
import Theorems.hex_c5.hex_be.Thm_Formalism_L2_SG_Pf_NcVal_VolUTr_TrW_one_mem
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b3.hex_39.Thm_GlobalTheory_Dec_IsZEigen_isZFinite
import Theorems.hex_13.hex_80.Thm_GlobalTheory_Doubling_IsRightSmooth_isKFinite
import Theorems.hex_36.hex_cd.Thm_GlobalTheory_EX_OB_ChGood_level
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_ce.hex_ee.Thm_GlobalTheory_GLq_LabelModel_level
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_96.hex_11.Thm_GlobalTheory_HermLB_isSmooth
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_8f.hex_b9.Thm_GlobalTheory_KeyFam_PerLev_level
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_37.hex_81.Thm_GlobalTheory_LocGL_HasSupport_isSmooth
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_98.hex_35.Thm_GlobalTheory_LocTriv_stable
import Theorems.hex_44.hex_a7.Thm_GlobalTheory_Mem_Col2_LevOk_level
import Theorems.hex_5b.hex_5d.Thm_GlobalTheory_Mem_Top_Ctx_Good_level
import Theorems.hex_6e.hex_30.Thm_GlobalTheory_MulSupp_level
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_d2.hex_3a.Thm_GlobalTheory_SelFun_Level_level
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_SmGL_IsSubquotient_isSmooth
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_14.hex_35.Thm_GlobalTheory_StepData_TypeDatum_isOpen
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_d4.hex_19.Thm_GlobalTheory_ThetaBundleSym_HasFactor_level
import Theorems.hex_5c.hex_c0.Thm_GlobalTheory_UT_MixedConv_level
import Theorems.hex_14.hex_3a.Thm_GlobalTheory_UT_ProdConv_level
import Theorems.hex_19.hex_d0.Thm_GlobalTheory_WeightTwo_level
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ce.hex_f3.Thm_GlobalTheory_ZJ_GenericInv_one_mem
import Theorems.hex_21.hex_79.Thm_GroundTheory_Automorphic_GL2Classical_IsWeightLevel_isKFinite
import Theorems.hex_bb.hex_8d.Thm_GroundTheory_LocalField_finiteDimensional_of_le
import Theorems.hex_e6.hex_9a.Thm_GroundTheory_ProfCoh_finiteDimensional_of_le
import Theorems.hex_c6.hex_45.Thm_PI_LocDualGen_FpU_span
import Theorems.hex_88.hex_4b.Thm_PI_LocMassTypW_SD_ext
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_94.hex_d6.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_c0.hex_26.Thm_WlocSk_Grp_one_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial UpperTheory.V UpperTheory.V.Af Matrix
open Ad3P Ad3P.CuspidalityAtInfinity
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
variable {V : Submodule ℂ (Ad3.G3 → ℂ)} (hV : Ad3.WhA V)
namespace Ad3P.CuspidalityAtInfinity
theorem _root_.solution (U : V →ₗ[ℂ] archSmooth ℚ 3)
    (hU1 : ∀ W : V, IsLeftInvariant (U W : Ad3.G3 → ℂ) ∧ HasModerateGrowth (U W : Ad3.G3 → ℂ) ∧
      IsCuspidal (U W : Ad3.G3 → ℂ) ∧ FourierWhittaker.whittaker (U W : Ad3.G3 → ℂ) = W)
    (hU2 : ∀ (W : V) h g, (U ⟨fun x => W.1 (x * h), hV.stable _ W.2 h⟩ : Ad3.G3 → ℂ) g = (U W : Ad3.G3 → ℂ) (g * h))
    (W : V) (hK : IsKFinite W.1) (hZ : IsZFinite (U W)) : IsAutomorphicForm (U W : Ad3.G3 → ℂ) where
  isLeftInvariant := (hU1 W).1
  isSmooth := ⟨(U W).2, fun g => by
    obtain ⟨O, hO⟩ := hV.level W.1 W.2
    filter_upwards [O.isOpen.mem_nhds O.one_mem] with y hy
    have e : (⟨fun x => W.1 (x * finEmb ℚ 3 y), hV.stable _ W.2 _⟩ : V) = W := Subtype.ext (funext fun x => hO x y hy)
    rw [← hU2 W (finEmb ℚ 3 y) g, e]⟩
  isKFinite := by
    unfold IsKFinite at hK ⊢
    set Sp := Submodule.span ℂ (Set.range fun k : (Reduction.maxCompact : Subgroup Ad3.G3) =>
      rightTranslate (k : Ad3.G3) W.1)
    have hle : Sp ≤ V := Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hV.stable _ W.2 _)
    let L : Sp →ₗ[ℂ] (Ad3.G3 → ℂ) := (archSmooth ℚ 3).subtype ∘ₗ U ∘ₗ Submodule.inclusion hle
    refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range L) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    refine ⟨⟨rightTranslate (k : Ad3.G3) W.1, Submodule.subset_span ⟨k, rfl⟩⟩, ?_⟩
    funext g
    exact hU2 W k g
  isZFinite := hZ
  hasModerateGrowth := (hU1 W).2.1
end Ad3P.CuspidalityAtInfinity
