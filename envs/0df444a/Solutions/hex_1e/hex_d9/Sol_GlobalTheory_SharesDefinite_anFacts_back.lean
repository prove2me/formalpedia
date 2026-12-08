-- Prove2me | solution 1 for GlobalTheory.SharesDefinite.anFacts_back
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T06:40:37.204479+00:00
-- url     : https://prove2.me/submissions/4ba4aa29-b4ee-4242-b9d0-42999d9941e5

import Mathlib
import Definitions.hex_27.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ThetaArchimedeanDataDefiniteModelsNonemptyStatement
import Definitions.hex_7b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_CuspReadingsSpanModelFormsShiftedWeightsStatement
import Definitions.hex_3d.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PointsInterpolationGenericSections
import Definitions.hex_a3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CuspFormVanishingAtPointsMulPowMemSpan
import Definitions.hex_ee.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LeadingProductsIndependentModuloDeepProducts
import Definitions.hex_e3.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ArchimedeanFlatDecompositionIndexing
import Definitions.hex_16.hex_51.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FinrankLowerBoundCuspFormVanishingLowCoeff
import Definitions.hex_bb.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CuspFormVanishingLowCoeffMemLeadingAddDeepSpan
import Definitions.hex_e8.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAlgIndependentCoeffsFlatDatum
import Definitions.hex_3c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsBaseEmbeddingReadingForms
import Definitions.hex_0b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InBasisIffPointValuesLinearIndependentSpan
import Definitions.hex_35.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsValueBasisInSpanningForms
import Definitions.hex_71.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShareRdOfInBasis
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShareRhoROfAnFacts
import Definitions.hex_b2.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NonemptyHeightOneSpectrumRingOfIntegers
import Definitions.hex_17.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InContainMROfAnFacts
import Definitions.hex_0a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ReadingsCuspAndIndependent
import Definitions.hex_e1.hex_f3.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneCusp
import Definitions.hex_ec.hex_43.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_GrowthConstantBoundGcR
import Definitions.hex_da.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_CuspFormBasisSharesDefiniteLiftIndex
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_ac.hex_15.Thm_Formalism_MainNotions_WeightAlgebra_ScalB_lower
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_bd.hex_24.Thm_GlobalTheory_CM_HermSq_IsSumOfNorms_zero
import Theorems.hex_0d.hex_86.Thm_GlobalTheory_DegreeGrowth_lower
import Theorems.hex_b3.hex_c4.Thm_GlobalTheory_DegreeGrowth_upper
import Theorems.hex_fb.hex_f8.Thm_GlobalTheory_LeadBound_IsDom_zero
import Theorems.hex_27.hex_44.Thm_GlobalTheory_LiftsToDetOne_lower
import Theorems.hex_61.hex_bb.Thm_GlobalTheory_LiftsToDetOne_upper
import Theorems.hex_73.hex_48.Thm_GlobalTheory_LiftsToSymplectic_lower
import Theorems.hex_fc.hex_d2.Thm_GlobalTheory_LiftsToSymplectic_upper
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_97.hex_0c.Thm_GlobalTheory_RigidGeneric_Agr_zero
import Theorems.hex_0b.hex_79.Thm_GlobalTheory_SW_HermLat_indep
import Theorems.hex_9c.hex_57.Thm_GlobalTheory_SymLin_Rep_zero
import Theorems.hex_06.hex_f9.Thm_GlobalTheory_UpperModel_upper
import Theorems.hex_70.hex_99.Thm_GlobalTheory_UpperRecord_upper
import Theorems.hex_b1.hex_a8.Thm_GlobalTheory_VolFin_lower
import Theorems.hex_55.hex_0b.Thm_GlobalTheory_VolFin_upper
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SharesDefinite
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace GlobalTheory.SharesDefinite
theorem _root_.solution (X : PJ D B P j) (E : PtExt X) (hM : IntAtExt X E) (n : SecNorm B)
    (R : Rdg (PJ.tol2NormAlt n.N n.h0 n.h1 n.h2 n.h3 n.h4 (xplus X E hM))) {N : ℕ} {ka wL wF : WeightFamilies.Wt D j}
    (w : Fin N → B.Cusp j wL) (t : Idx D j N → ℂ) (Tn : ℕ) (CR c : ℝ) {δ : ℕ} (xs : Fin δ → R.Y)
    (hg : R.Generic t) (hF : AnFacts R w t ka wF Tn (WeightFamilies.MggK n.base CR Tn c j ka) xs) :
    (rdgBack X E hM n R).Generic t ∧ AnFacts (rdgBack X E hM n R) w t ka wF Tn (WeightFamilies.MggK B CR Tn c j ka) xs :=
  ⟨hg, hF.zero, hF.interp, hF.vandiv, hF.indep, hF.upper, hF.lower, hF.contain⟩
end GlobalTheory.SharesDefinite
