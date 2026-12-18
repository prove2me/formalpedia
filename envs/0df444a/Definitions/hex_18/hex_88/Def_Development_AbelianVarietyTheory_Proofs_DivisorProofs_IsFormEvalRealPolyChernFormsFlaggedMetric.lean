-- Prove2me | Definitions.hex_18.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormEvalRealPolyChernFormsFlaggedMetric
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormEvalRealPolyChernFormsFlaggedMetric
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T00:14:59.214755+00:00
-- url     : https://prove2.me/theorems/18882fae-6dfb-504d-811a-5d97eb706ed9
-- title:
--   Is Form Eval Real Poly Chern Forms Flagged Metric
-- statement:
--   Definitions and structural lemmas for Is Form Eval Real Poly Chern Forms Flagged Metric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFormEvalRealPolyChernFormsFlaggedMetric.lean

import Mathlib
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_35.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormFieldDbarCohomologousTwoConnectionsStatement
import Definitions.hex_87.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGramConnectionPairOfTwoFlaggedMetricsStatement
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc
open scoped Matrix ContDiff ComplexOrder
namespace GlobalTheory.ChernCalc
end GlobalTheory.ChernCalc


