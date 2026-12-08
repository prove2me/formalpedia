-- Prove2me | solution 1 for GlobalTheory.SharesDefinite.sharesAt_of_anFacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T06:40:43.93298+00:00
-- url     : https://prove2.me/submissions/4acdddbd-76ab-4849-aff2-777fab0c13e9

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
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_90.hex_a5.Thm_GlobalTheory_FibreLinInd_top_le_iff
import Theorems.hex_29.hex_39.Thm_GlobalTheory_PointInterp_top_le_iff
import Theorems.hex_b3.hex_e0.Thm_GlobalTheory_Shares_Contain_inContainMR_of_anFacts
import Theorems.hex_b5.hex_2e.Thm_GlobalTheory_Shares_exists_valueBasis_in_spanning
import Theorems.hex_f5.hex_c6.Thm_GlobalTheory_Shares_inBasis_iff_vals
import Theorems.hex_1b.hex_81.Thm_GlobalTheory_Shares_nonempty_heightOneSpectrum_ringOfIntegers
import Theorems.hex_8d.hex_6a.Thm_GlobalTheory_Shares_shareRd_of_inBasis
import Theorems.hex_21.hex_5c.Thm_GlobalTheory_Shares_shareRhoP_of_anFacts
import Theorems.hex_f5.hex_9e.Thm_GlobalTheory_Shares_shareRhoR_of_anFacts
import Theorems.hex_40.hex_58.Thm_GlobalTheory_TorsionZero_top_le_iff
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_9f.hex_23.Thm_GlobalTheory_Up_FreeBall_le
import Theorems.hex_e7.hex_82.Thm_GlobalTheory_ZH_CrdCalc_top_le_iff
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub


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
theorem _root_.solution (X : PJ D B P j) {ka wL wF : WeightFamilies.Wt D j} (G₀ : GlobalFamilyData X ka wL wF) (S : Scal B) (Tn : ℕ) (c : ℝ)
    (R : Rdg X) (t : Idx D j G₀.N → ℂ) {δ : ℕ} (xs : Fin δ → R.Y) (hg : R.Generic t)
    (hF : AnFacts R G₀.w t ka wF Tn (WeightFamilies.MggK B (7 : ℝ) Tn c j ka) xs) (hka : addL wF wL Tn = ka)
    (hD : 2 ≤ WeightFamilies.dimY D j) (hT : 11 * WeightFamilies.dimY D j ^ 2 ≤ Tn) (hL : LatAt B j ka)
    (hS : ∃ β : ℝ, ShortG X (X.wF0 wL wF) (X.Thc S.s0 (X.wF0 wL wF)) β)
    (Sh : Set (B.Cusp j wF)) (hSh : Submodule.span B.KO Sh = ⊤) : GlobalTheory.RunJoin.SharesAt G₀ S Tn c Sh := by
  obtain ⟨θ, hθ, hli⟩ := GlobalTheory.Shares.exists_valueBasis_in_spanning D _ _ j X ka wL wF G₀.N G₀.w R t Tn
    _ δ xs hF Sh hSh
  refine ⟨δ, θ, hθ, ?_⟩
  intro rz alz th0 zc rq th iet et
  have hlt : WeightFamilies.dimY D j < Tn := by nlinarith
  have hB : ∀ la, InBasis (FamilyHypotheses.refill G₀ δ θ rz alz th0 zc rq th iet et) la := fun la =>
    (GlobalTheory.Shares.inBasis_iff_vals D _ _ j X ka wL wF (FamilyHypotheses.refill G₀ δ θ rz alz th0 zc rq th iet et) R t Tn _ δ xs
      hg hF hka la).2 ⟨hli, rfl⟩
  obtain ⟨β, Sg, hsub, hspan, -⟩ := hS
  refine ⟨hB, ?_, ?_, ?_, fun la => ?_⟩
  · obtain ⟨la⟩ := nonempty_heightOneSpectrum_ringOfIntegers B.KO
    exact shareRd_of_inBasis D _ _ j X ka wL wF (FamilyHypotheses.refill G₀ δ θ rz alz th0 zc rq th iet et)
      R t Tn _ δ xs hg hF hka hlt (by omega) hL ⟨la, hB la⟩
  · exact shareRhoR_of_anFacts D _ _ j X ka wL wF (FamilyHypotheses.refill G₀ δ θ rz alz th0 zc rq th iet et)
      R t Tn _ δ xs hg hF hka hD hT hL S
  · exact shareRhoP_of_anFacts D _ _ j X ka wL wF G₀.N G₀.w R t Tn 7 c δ xs hF hD hT hL
  · refine Contain.inContainMR_of_anFacts D _ _ j X ka wL wF
      (FamilyHypotheses.refill G₀ δ θ rz alz th0 zc rq th iet et) R t Tn 7 c δ xs hg hF hka hlt.le S ?_ la (hB la)
    exact top_le_iff.1 (hspan ▸ Submodule.span_mono hsub)
end GlobalTheory.SharesDefinite
