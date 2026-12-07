-- Prove2me | solution 1 for GlobalTheory.ChernDegree.cxDeg_eq_ratDeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T19:09:42.481948+00:00
-- url     : https://prove2.me/submissions/2587c02d-f352-4049-aa96-f3266e98c5f3

import Mathlib
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_c2.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMapEqOfMemPtsIn
import Definitions.hex_e5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExceptional
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Definitions.hex_ba.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVBAndClsDetOfShortExact
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyHomologyEquiv
import Definitions.hex_86.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericallySmoothModel
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_8b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFibreProjectiveCurveStatement
import Definitions.hex_77.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveSingularPointsFiniteStatement
import Definitions.hex_4f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOneSubbundleSplitAtPointsStatement
import Definitions.hex_f2.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SaturatedCokernelVectorBundleStatement
import Definitions.hex_4a.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisationArithmeticCurveStatement
import Definitions.hex_30.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalCurveSmoothNearPointStatement
import Definitions.hex_45.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalDegreePullbackFiniteStatement
import Definitions.hex_82.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicChartSmoothStatement
import Definitions.hex_13.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernIntegralEqOrderSumStatement
import Definitions.hex_85.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalDegreeEqOrderSumStatement
import Definitions.hex_e4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexPointSumOverResiduesStatement
import Definitions.hex_fd.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernIntegralEqDegree
import Theorems.hex_f1.hex_eb.Thm_GlobalTheory_ChernDegree_degOfRank_pull
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_c4.hex_c3.Thm_GlobalTheory_Conormal_map_comp
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_b3.hex_7d.Thm_GlobalTheory_T_rational_fibre_projective_curve
import Theorems.hex_93.hex_fa.Thm_GlobalTheory_VB_IsVB_lbIso_det_pullback
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_51.hex_08.Thm_GlobalTheory_ratDeg_eq_degLB
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open GlobalTheory GlobalTheory.Points GlobalTheory.ChartGlue GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory.CechPic (cls)
open GlobalTheory.LB (toMod)
open Limits (cokernel IsZero)
open scoped ContDiff ENNReal
open GlobalTheory GlobalTheory.ChernDegree
variable {k : Type} [CommRing k] {X Y : Scheme.{0}} {p : X ⟶ Sp k} {σ : k →+* ℂ}
namespace GlobalTheory.ChernDegree
theorem _root_.solution (hX : IsArithVar p 1) {E : X.Modules} {r : ℕ} (hE : IsVB E r) :
    cxDeg p E r = ratDeg p (det E r) := by
  have hC := GlobalTheory.T.rational_fibre_projective_curve k X p hX
  have := hC.isIntegral
  have e : spMap (algebraMap ℚ ℂ) ≫ spMap (Int.castRingHom ℚ) = spMap (Int.castRingHom ℂ) := by
    rw [← Spec.map_comp]
    congr 1
  have H₀ : IsPullback (cxFibre.fst p) (cxFibre.snd p) (p ≫ spMap (Int.castRingHom k))
      (spMap (algebraMap ℚ ℂ) ≫ spMap (Int.castRingHom ℚ)) := by
    rw [e]
    exact IsPullback.of_hasPullback _ _
  let π := (ratFibre.isPullback p).lift (cxFibre.fst p) (cxFibre.snd p ≫ spMap (algebraMap ℚ ℂ))
    (by rw [Category.assoc]; exact H₀.w)
  have hπ : π ≫ ratFibre.fst p = cxFibre.fst p := IsPullback.lift_fst _ _ _ _
  have H : IsPullback π (cxFibre.snd p) (ratFibre.snd p) (spMap (algebraMap ℚ ℂ)) :=
    IsPullback.of_right (hπ ▸ H₀) (IsPullback.lift_snd _ _ _ _) (ratFibre.isPullback p)
  have hF := hE.pullback (ratFibre.fst p)
  have i : (Scheme.Modules.pullback π).obj ((Scheme.Modules.pullback (ratFibre.fst p)).obj E) ≅
      (Scheme.Modules.pullback (cxFibre.fst p)).obj E :=
    (Scheme.Modules.pullbackComp π _).app E ≪≫ (Scheme.Modules.pullbackCongr hπ).app E
  rw [ratDeg_eq_degLB hE.isLB_det, degLB_congr (Semi.LB.isLB_pull hE.isLB_det _) hF.isLB_det
    (hE.lbIso_det_pullback _), cxDeg, ← degOfRank_congr ℂ i]
  exact degOfRank_pull hC H r _ hF
end GlobalTheory.ChernDegree
