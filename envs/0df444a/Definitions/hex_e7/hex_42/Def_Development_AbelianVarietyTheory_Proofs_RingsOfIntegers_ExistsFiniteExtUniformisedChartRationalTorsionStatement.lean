-- Prove2me | Definitions.hex_e7.hex_42.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsFiniteExtUniformisedChartRationalTorsionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsFiniteExtUniformisedChartRationalTorsionStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T23:05:11.317519+00:00
-- url     : https://prove2.me/theorems/e742b2b2-fe3e-5e22-92a6-3a56ea699372
-- title:
--   Exists Finite Ext Uniformised Chart Rational Torsion Statement
-- statement:
--   Definitions and structural lemmas for Exists Finite Ext Uniformised Chart Rational Torsion Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsFiniteExtUniformisedChartRationalTorsionStatement.lean

import Mathlib
import Definitions.hex_67.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsFiniteExtUniformisedChartRationalTorsion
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


