-- Prove2me | Definitions.hex_bd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GeneratorSectionExpansionNuNonnegStatement
-- name    : Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GeneratorSectionExpansionNuNonnegStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:05:28.403781+00:00
-- url     : https://prove2.me/theorems/bdc179c7-6bc9-5dbd-a2b2-ff7f5493f9d0
-- title:
--   Generator Section Expansion Nu Nonneg Statement
-- statement:
--   Definitions and structural lemmas for Generator Section Expansion Nu Nonneg Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/GeneratorSectionExpansionNuNonnegStatement.lean

import Mathlib
import Definitions.hex_4b.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GeneratorSectionExpansionNuNonneg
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
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm


