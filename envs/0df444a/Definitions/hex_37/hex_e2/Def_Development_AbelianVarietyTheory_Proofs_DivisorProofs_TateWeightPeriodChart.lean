-- Prove2me | Definitions.hex_37.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateWeightPeriodChart
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateWeightPeriodChart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T19:32:25.284491+00:00
-- url     : https://prove2.me/theorems/37e2d34c-9dac-55bc-b29f-fd6dd9db7ff2
-- title:
--   Tate Weight Period Chart
-- statement:
--   Definitions and structural lemmas for Tate Weight Period Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateWeightPeriodChart.lean

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_30.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubicalMetricStatement
import Definitions.hex_34.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareIsoIsometryCubicalStatement
import Definitions.hex_e4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicLogOnConvex
import Definitions.hex_16.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricRatioPeriodicConstantStatement
import Definitions.hex_c1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartLatticeInvarianceStatement
import Definitions.hex_c6.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartContinuousFibreStatement
import Definitions.hex_90.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLineBundlePeriodFramingStatement
import Definitions.hex_00.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTateMetricPeriodFormulaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
namespace GlobalTheory.TateChart
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (IsPeriodMap IsFactor IsBundleIso mulPullFactor transl mulN)
end GlobalTheory.TateChart


