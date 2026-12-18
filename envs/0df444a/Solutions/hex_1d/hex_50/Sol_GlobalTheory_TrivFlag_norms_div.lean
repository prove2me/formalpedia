-- Prove2me | solution 1 for GlobalTheory.TrivFlag.norms_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T06:43:36.742567+00:00
-- url     : https://prove2.me/submissions/36b17420-14f1-455b-8f28-5529f1427db0

import Mathlib
import Definitions.hex_bd.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionFormExistsStatement
import Definitions.hex_e0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithClassFormPropertiesStatement
import Definitions.hex_dc.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsTensorProductStatement
import Definitions.hex_c7.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsDualBundleStatement
import Definitions.hex_af.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeightBoundedByPrimeWeightsStatement
import Definitions.hex_96.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeDivisorsEffectiveFiniteDisjointStatement
import Definitions.hex_58.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralSubschemePrimeFibreStatement
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightOfRationalSectionViaDivisorStatement
import Definitions.hex_da.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGreenDifferenceDeterminantLe
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_cc.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsAtOfNorms
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_bb.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumEulerCharTwistsFlagTrivialStatement
import Definitions.hex_48.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTrivialNsmulCharPStatement
import Definitions.hex_48.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiDifferenceVanishesOfInvarianceStatement
import Definitions.hex_4d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubschemeProjOverModLStatement
import Definitions.hex_37.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverInducedMetricsArithStatement
import Definitions.hex_dd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonomialEqProd
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_a2.hex_a2.Thm_GlobalTheory_ArInt_Model_IsConst_tens
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_4b.hex_3b.Thm_GlobalTheory_CoverNorm_Norms_congr
import Theorems.hex_d8.hex_84.Thm_GlobalTheory_CoverNorm_Norms_dual
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_10.hex_1c.Thm_GlobalTheory_LineNorm_Add_GivenBy_tens
import Theorems.hex_da.hex_d8.Thm_GlobalTheory_LineNorm_Good_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_88.hex_74.Thm_GlobalTheory_SubClosure_IsPt_ne_zero
import Theorems.hex_7b.hex_f1.Thm_GlobalTheory_T_norms_dual_bundle
import Theorems.hex_c5.hex_7e.Thm_GlobalTheory_T_norms_tensor_product
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_ee.hex_66.Thm_GlobalTheory_TrivFlag_NormsAt_congr
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_bc.hex_5f.Thm_GlobalTheory_Weight_SemiPos_tens
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx
open scoped Classical
open MvPolynomial
open GlobalTheory GlobalTheory.TrivFlag
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
namespace GlobalTheory.TrivFlag
theorem _root_.solution {V : Cover Y} {A A' : Adl (cxSt F) Y} {L L' : HermLB V.p} {m : ℕ} (e : A' = { A with lg := A'.lg })
    (h : Norms V L (fun x => genAt A.D x ^ m) (fun σ y => m * lnAdl A σ y) fun v e y => m * A.lg v e y)
    (h' : Norms V L' (fun x => genAt A'.D x ^ m) (fun σ y => m * lnAdl A' σ y) fun v e y => m * A'.lg v e y) :
    Norms V (L.tens L'.dual) (fun _ => 1) (fun _ _ => 0) fun v ε y => (m : ℝ) * (A.lg v ε y - A'.lg v ε y) := by
  obtain ⟨_, _, _, _, lg'⟩ := A'
  cases e
  refine (GlobalTheory.T.norms_tensor_product F Y V _ _ _ _ _ _ _ _ h (GlobalTheory.T.norms_dual_bundle F Y V _ _ _ _ h')).congr (fun x => ?_) (fun σ y => ?_)
    fun v ε y => ?_
  · exact mul_inv_cancel₀ (pow_ne_zero _ (Units.ne_zero _))
  · exact add_neg_cancel _
  · ring
end GlobalTheory.TrivFlag
