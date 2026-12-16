-- Prove2me | solution 1 for P2M_GlobalTheory_T_proportional__8a4d88a719ca
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:32:43.10805+00:00
-- url     : https://prove2.me/submissions/1653a80e-5143-459b-a69c-aeadd481d144

import Mathlib
import Definitions.hex_f2.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_Proportional
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_88.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ProportionalStatement
import Theorems.hex_f3.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_PB_proportional


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Proportional := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.proportional | exact GlobalTheory.CompanionTheory.Ar.PB.proportional | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.proportional <;> assumption)
end _root_.GlobalTheory.T
