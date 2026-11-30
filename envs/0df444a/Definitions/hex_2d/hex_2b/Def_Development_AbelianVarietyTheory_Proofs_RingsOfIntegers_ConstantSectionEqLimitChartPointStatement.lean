-- Prove2me | Definitions.hex_2d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantSectionEqLimitChartPointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantSectionEqLimitChartPointStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T07:33:50.152244+00:00
-- url     : https://prove2.me/theorems/2d2b8d74-c588-5e9b-b88e-3b67bcae0c7d
-- title:
--   Constant Section Eq Limit Chart Point Statement
-- statement:
--   Definitions and structural lemmas for Constant Section Eq Limit Chart Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ConstantSectionEqLimitChartPointStatement.lean

import Mathlib
import Definitions.hex_b5.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantSectionEqLimitChartPoint
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmallPointsSubstitutionAlgHomSinglePoint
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
open GlobalTheory.TransUnit


