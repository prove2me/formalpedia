-- Prove2me | solution 1 for GlobalTheory.T.flag_height
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:03:21.888482+00:00
-- url     : https://prove2.me/submissions/a15c485c-755d-4e92-8114-5e74ebdce803

import Mathlib
import Definitions.hex_01.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagHeight
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_47.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagHeightStatement
import Theorems.hex_c5.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_PB_flagHeight_holds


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
theorem _root_.solution : FlagHeight := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.flagHeight_holds | exact GlobalTheory.CompanionTheory.Ar.PB.flagHeight_holds | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.flagHeight_holds <;> assumption)
end _root_.GlobalTheory.T
