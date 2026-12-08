-- Prove2me | Definitions.hex_da.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_CuspFormBasisSharesDefiniteLiftIndex
-- name    : Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_CuspFormBasisSharesDefiniteLiftIndex
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T04:13:54.794949+00:00
-- url     : https://prove2.me/theorems/da4091bc-6060-5d44-ba04-211e47c9f365
-- title:
--   Cusp Form Basis Shares Definite Lift Index
-- statement:
--   Definitions and structural lemmas for Cusp Form Basis Shares Definite Lift Index, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/CuspFormBasisSharesDefiniteLiftIndex.lean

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
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_0b.hex_79.Thm_GlobalTheory_SW_HermLat_indep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SharesDefinite
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
section Lower
open GlobalTheory.LowerBound
end Lower
section Contain
open GlobalTheory.Containment
end Contain
section Abstract
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
def rdgBack (X : PJ D B P j) (E : PtExt X) (hM : IntAtExt X E) (n : SecNorm B)
    (R : Rdg (PJ.tol2NormAlt n.N n.h0 n.h1 n.h2 n.h3 n.h4 (xplus X E hM))) : Rdg X :=
  ⟨R.Y, R.σ, R.ev, R.ev_smul, R.indep⟩
end Abstract
end GlobalTheory.SharesDefinite


