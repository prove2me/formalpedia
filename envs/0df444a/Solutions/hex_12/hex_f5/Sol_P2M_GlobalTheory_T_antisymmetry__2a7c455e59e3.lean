-- Prove2me | solution 1 for P2M_GlobalTheory_T_antisymmetry__2a7c455e59e3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:28:38.910221+00:00
-- url     : https://prove2.me/submissions/230f618b-b3fa-4af3-a254-69205fe25183

import Mathlib
import Definitions.hex_97.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_Antisymmetry
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_19.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AntisymmetryStatement
import Theorems.hex_5b.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_PB_Top_antisymmetry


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
theorem _root_.solution : Antisymmetry := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.Top.antisymmetry | exact GlobalTheory.CompanionTheory.Ar.PB.Top.antisymmetry | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.Top.antisymmetry <;> assumption)
end _root_.GlobalTheory.T
