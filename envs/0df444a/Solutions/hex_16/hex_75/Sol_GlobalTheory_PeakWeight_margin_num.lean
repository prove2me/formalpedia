-- Prove2me | solution 1 for GlobalTheory.PeakWeight.margin_num
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:29:28.163925+00:00
-- url     : https://prove2.me/submissions/4bc377ed-6eab-4093-992b-655c9070597f

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_e6.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfC
import Definitions.hex_06.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfM
import Definitions.hex_94.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_DifferentiableChart
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_81.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFactorAndDensityNearOneInFlagChart
import Definitions.hex_0d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramChartSubFormEntryLe
import Definitions.hex_b7.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartBallWeightPotentialDensityBoundsStatement
import Definitions.hex_6d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpperTriangularNearUnitDiagonalOfTwistedGramNearStatement
import Definitions.hex_be.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusStrictLowerComparisonNearIdentityStatement
import Definitions.hex_a6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormsTransportToOrthonormalChartOriginStatement
import Definitions.hex_d7.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMarginOrthonormalChartOriginStatement
import Definitions.hex_b3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormCutoffLogWeightLowerBoundStatement
import Definitions.hex_31.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarDerivCutoffNormSqBoundAnnulusStatement
import Definitions.hex_84.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartBallExtendByZeroInvariantStatement
import Definitions.hex_59.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyNotMemChartBallSaturationStatement
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantExtensionMeasurableContDiffOnChartStatement
import Definitions.hex_d3.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHormanderPeakCutoffSingularWeights
import Theorems.hex_4f.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_DVR_n4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.PeakWeight
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.PeakWeight
theorem _root_.solution {A D f r T ρ : ℝ} (hA : 0 ≤ A) (hρ2 : 1 / ρ ^ 2 = 40000 * r ^ 4) (hD : D ≤ f * r ^ 2)
    (n1 : 1 ≤ T) (n2 : r ≤ T) (n4 : f * r ^ 2 ≤ T) (n6 : f * r ^ 2 * r ^ 4 ≤ T) (n7 : r ^ 4 ≤ T) :
    2 * (D * ((13 * A + 20) / ρ ^ 2) + A ^ 2 / ρ ^ 2) ≤
      (8 + 80000 * (13 * A + 20 + A ^ 2)) * T - (4 * f * r ^ 2 + 1) - 2 * r := by
  have e1 : (13 * A + 20) / ρ ^ 2 = (13 * A + 20) * (40000 * r ^ 4) := by rw [← hρ2]; ring
  have e2 : A ^ 2 / ρ ^ 2 = A ^ 2 * (40000 * r ^ 4) := by rw [← hρ2]; ring
  have i1 : D * r ^ 4 ≤ T := le_trans (mul_le_mul_of_nonneg_right hD (by positivity)) n6
  have i2 := mul_le_mul_of_nonneg_left i1 (show 0 ≤ 13 * A + 20 by positivity)
  have i3 := mul_le_mul_of_nonneg_left n7 (sq_nonneg A)
  rw [e1, e2]
  linarith
end GlobalTheory.PeakWeight
