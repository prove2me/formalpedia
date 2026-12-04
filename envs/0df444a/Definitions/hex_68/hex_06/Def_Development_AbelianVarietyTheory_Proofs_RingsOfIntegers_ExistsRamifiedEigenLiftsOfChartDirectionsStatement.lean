-- Prove2me | Definitions.hex_68.hex_06.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsRamifiedEigenLiftsOfChartDirectionsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsRamifiedEigenLiftsOfChartDirectionsStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T11:07:34.079695+00:00
-- url     : https://prove2.me/theorems/6806d1b7-182a-5e82-b346-a6555a8cc437
-- title:
--   Exists Ramified Eigen Lifts Of Chart Directions Statement
-- statement:
--   Definitions and structural lemmas for Exists Ramified Eigen Lifts Of Chart Directions Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsRamifiedEigenLiftsOfChartDirectionsStatement.lean

import Mathlib
import Definitions.hex_9b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsRamifiedEigenLiftsOfChartDirections
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_79.hex_0a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceIdem
import Definitions.hex_70.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ChartValJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt


