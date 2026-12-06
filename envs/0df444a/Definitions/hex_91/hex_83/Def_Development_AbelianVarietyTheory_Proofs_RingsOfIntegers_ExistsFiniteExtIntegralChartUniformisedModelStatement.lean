-- Prove2me | Definitions.hex_91.hex_83.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsFiniteExtIntegralChartUniformisedModelStatement
-- name    : Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsFiniteExtIntegralChartUniformisedModelStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T20:12:20.7973+00:00
-- url     : https://prove2.me/theorems/9183c016-90d4-5bcd-be12-6729cefc64fa
-- title:
--   Exists Finite Ext Integral Chart Uniformised Model Statement
-- statement:
--   Definitions and structural lemmas for Exists Finite Ext Integral Chart Uniformised Model Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsFiniteExtIntegralChartUniformisedModelStatement.lean

import Mathlib
import Definitions.hex_c1.hex_65.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsFiniteExtIntegralChartUniformisedModel
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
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


