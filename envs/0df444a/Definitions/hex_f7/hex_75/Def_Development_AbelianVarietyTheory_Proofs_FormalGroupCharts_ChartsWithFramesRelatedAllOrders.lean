-- Prove2me | Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartsWithFramesRelatedAllOrders
-- name    : Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartsWithFramesRelatedAllOrders
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T14:08:20.812269+00:00
-- url     : https://prove2.me/theorems/f7751597-fccd-5925-aa31-b21a1592ec57
-- title:
--   Charts With Frames Related All Orders
-- statement:
--   Definitions and structural lemmas for Charts With Frames Related All Orders, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/ChartsWithFramesRelatedAllOrders.lean

import Mathlib
import Definitions.hex_d4.hex_10.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_AdditionLawSecondIdentity
import Definitions.hex_be.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsCoordinateRelationUniversalJetsStatement
import Definitions.hex_86.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartLawActionEqTransportedOfCoordRelStatement
import Definitions.hex_ca.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_TangentDirectionTwoChartsLinearPartStatement
import Definitions.hex_d9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetFramesDifferByUnitEachOrderStatement
import Definitions.hex_f7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameRatioFirstPartialLawStatement
import Definitions.hex_f5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameRatioSecondPartialLawStatement
import Definitions.hex_08.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameRatioSymmetrySeriesStatement
import Definitions.hex_9e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameRatioAdjointnessSeriesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.TB (dLin transF IsInvPair dAct)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ChartCmp
namespace GlobalTheory.ChartCmp
end GlobalTheory.ChartCmp


