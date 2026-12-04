-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_PF_of_found_fa90f729c35c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:38:55.369035+00:00
-- url     : https://prove2.me/submissions/668b9da1-ce71-4fbf-9bf9-32d128b69f5d

import Mathlib
import Definitions.hex_3b.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_ContractMixedFieldStatement
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_37.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ArithVarZero
import Definitions.hex_7c.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PfAtZero
import Definitions.hex_18.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPFStep
import Definitions.hex_2a.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPFSecRed
import Definitions.hex_1a.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPFVert
import Definitions.hex_f4.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPFIntZero
import Definitions.hex_ce.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPFHoriz
import Definitions.hex_79.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPFFibreSum
import Definitions.hex_56.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPFFibreBij
import Definitions.hex_1b.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_EqZeroOfEventuallyEval
import Definitions.hex_77.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRatioAlgDep
import Definitions.hex_b4.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_LeviOfRealSmulRight
import Definitions.hex_6f.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_MixedDiscEqZeroOfMulVec
import Definitions.hex_ac.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiProjPrimeImageZ
import Definitions.hex_eb.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_TableDegreeThreeBase
import Definitions.hex_cf.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiHomogRenameCoordPow
import Definitions.hex_fd.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PConsequences
import Definitions.hex_5a.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsHorizontalImageZIff
import Definitions.hex_f2.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsHorizontalImageZ
import Definitions.hex_81.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsAlt
import Definitions.hex_87.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsRest
import Definitions.hex_71.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChartRankAdjoin
import Definitions.hex_00.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_QuotientMapImageZInjective
import Definitions.hex_81.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsIntegralLogNormRat
import Definitions.hex_ab.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PullWMemFibre
import Definitions.hex_34.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ExistsSheetPullW
import Definitions.hex_15.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_Imports
import Theorems.hex_dd.hex_36.Thm_P2M_GroundTheory_Heights__Heights_ConeTrdeg_proof_69ca55d428ae
import Theorems.hex_82.hex_08.Thm_P2M_GroundTheory_Heights__Heights_CoordConeArithVar_proof_c88814975c4f
import Theorems.hex_70.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_proof_c7e248874611
import Theorems.hex_99.hex_12.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_proof_cbc4c0b8ad90
import Theorems.hex_61.hex_40.Thm_P2M_GroundTheory_Heights__Heights_IntDomainDim_proof_5fd7126bc8a9
import Theorems.hex_f1.hex_40.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionCycle_proof_66fb8ab5357f
import Theorems.hex_1f.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionFifth_proof_593927831470
import Theorems.hex_bd.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionHorizontal_proof_31ee685b3cb6
import Theorems.hex_fb.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionIntegral_proof_f9409fa74240
import Theorems.hex_1d.hex_af.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionSecond_proof_8115ad68639e
import Theorems.hex_62.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionVertical_proof_fc75f5494369
import Theorems.hex_7c.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_Inter_ChartRankAdjoin_proof_6c9e7d5dfa01
import Theorems.hex_b0.hex_99.Thm_P2M_GroundTheory_Heights__Heights_Inter_Conservation_proof_64ddc3fb2a9b
import Theorems.hex_e9.hex_87.Thm_P2M_GroundTheory_Heights__Heights_Inter_GenericPointExists_proof_ea6d93ea06df
import Theorems.hex_49.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_Inter_InductiveIntersectionFormula_proof_1eabbcf8aa5d
import Theorems.hex_7f.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_Inter_IntersectionWithSection_proof_1a599d8bdc97
import Theorems.hex_96.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_Inter_PFFibreBij_proof_a67155c32cad
import Theorems.hex_15.hex_82.Thm_P2M_GroundTheory_Heights__Heights_Inter_PFFibreSum_proof_84e76e5d12a5
import Theorems.hex_6f.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Inter_PFHoriz_proof_6881e5826e1b
import Theorems.hex_c3.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_Inter_PFIntZero_proof_6a5e648a7708
import Theorems.hex_7a.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_Inter_PFSecRed_proof_dc58c199601a
import Theorems.hex_4c.hex_76.Thm_P2M_GroundTheory_Heights__Heights_Inter_PFStep_proof_b3c9d63aeff2
import Theorems.hex_bf.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_Inter_PFVert_proof_4d38bcc1f8e6
import Theorems.hex_9e.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_Inter_ProjectivePointVertical_proof_a79ac426f0e0
import Theorems.hex_92.hex_91.Thm_P2M_GroundTheory_Heights__Heights_Inter_PushforwardArithIntersection_proof_f5a8d74a2887
import Theorems.hex_b4.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Inter_PushforwardProjLineFlag_proof_0ad55c9298fb
import Theorems.hex_f3.hex_96.Thm_P2M_GroundTheory_Heights__Heights_Inter_PushforwardProjectivePoint_proof_8635eeb8fcd1
import Theorems.hex_f8.hex_27.Thm_P2M_GroundTheory_Heights__Heights_Inter_RatR_proof_123a7cd2d031
import Theorems.hex_d4.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Inter_RatioAlgDep_proof_694fc5d5d67b
import Theorems.hex_5c.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_Inter_VerticalDegree_proof_8544e4bdb78b
import Theorems.hex_a9.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_Inter_arithVarZero_56f17dda19d2
import Theorems.hex_b5.hex_15.Thm_P2M_GroundTheory_Heights__Heights_Inter_pointFormEuler_holds_proof_c7e091d8c81d
import Theorems.hex_f1.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_Inter_pointFormRank_holds_proof_904d0481e96a
import Theorems.hex_86.hex_87.Thm_P2M_GroundTheory_Heights__Heights_Inter_pointForm_holds_proof_8906e61147dc
import Theorems.hex_62.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_Inter_pullbackDensity_holds_proof_545ce4549c23
import Theorems.hex_88.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumPoint_proof_19b16af12153
import Theorems.hex_55.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_divSuppArith


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.Inter
namespace GroundTheory.Heights₂.Heights.Targets
namespace PF
theorem _root_.solution
    (hInt : PtsIntegrableStatement) (hIm : ImageArithStatement) (hFD : FibreDimStatement)
    (hCM : ContractMixedStatement) (hCMF : ContractMixedFieldStatement)
    (hRes : ResExistsStatement)
    (hGeo : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)], GeoNumStatement ι)
    (hEU : ∀ (F : Type) [Field F] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)],
      ExistsUniqueStatement F ι)
    (hPC : ∀ (F : Type) [Field F] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)]
      (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)], ProjContractStatement F ι ι')
    (hPD : ∀ (F : Type) [Field F] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)]
      (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)], ProjDegStatement F ι ι')
    (hMult : ∀ (F : Type) [Field F] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)],
      ReciprocityTheory.ChartRestriction.G.AI.I1.MultilinStatement F ι)
    (hDivPush : ArithmeticIntersectionDivisorPushforward.Statement) (hPullPush : pullbackPushforward_holds.Statement)
    (hPullCount : PullbackDegreeCount.Statement) (hFDZ : FibreDimensionZero.Statement)
    (hVDA : VerticalDegreeAfterAdjoining.Statement) (hFM : PFFibreMult.Statement) :
    ReciprocityTheory.ChartRestriction.G.AI.I4.PFStatement := by
  have hRank : pointFormRank_holds.Statement := pointFormRank_holds.proof RatioAlgDep.proof
  have hP0 : PushforwardProjectivePoint.Statement :=
    PushforwardProjectivePoint.proof hIm (pointForm_holds.proof hRank pointFormEuler_holds.proof) (ProjectivePointVertical.proof hGeo hEU hPC)
  have hCyc : ArithmeticIntersectionCycle.Statement :=
    ArithmeticIntersectionCycle.proof (ArithmeticIntersectionHorizontal.proof divSuppArith hIm hP0)
      (ArithmeticIntersectionVertical.proof hGeo hEU hPC hPD (VerticalDegree.proof hFDZ ChartRankAdjoin.proof hVDA))
      hDivPush GenericPointExists.proof hEU
  have hAI3 : PushforwardArithIntersection.Statement :=
    PushforwardArithIntersection.proof arithVarZero (RatR.proof hInt) hCyc
      (ArithmeticIntersectionIntegral.proof hInt (IntersectionWithSection.proof hRes hPullPush hPullCount pullbackDensity_holds.proof))
  have hStep : PFStep.Statement :=
    PFStep.proof (PFSecRed.proof hMult hFD) (PFVert.proof hGeo hEU hCMF) (PFIntZero.proof hRank)
      PFHoriz.proof (PFFibreSum.proof hFD PFFibreBij.proof hFM) hIm hCM
  exact PushforwardProjLineFlag.proof hAI3 hStep
end PF
end GroundTheory.Heights₂.Heights.Targets
