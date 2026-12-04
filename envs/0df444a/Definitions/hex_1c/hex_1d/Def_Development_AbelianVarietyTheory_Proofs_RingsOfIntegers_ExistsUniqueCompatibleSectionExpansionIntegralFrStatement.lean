-- Prove2me | Definitions.hex_1c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniqueCompatibleSectionExpansionIntegralFrStatement
-- name    : Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniqueCompatibleSectionExpansionIntegralFrStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:46:20.556947+00:00
-- url     : https://prove2.me/theorems/1c1d14e3-46d6-50ff-918e-8393ef055d96
-- title:
--   Exists Unique Compatible Section Expansion Integral Fr Statement
-- statement:
--   Definitions and structural lemmas for Exists Unique Compatible Section Expansion Integral Fr Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsUniqueCompatibleSectionExpansionIntegralFrStatement.lean

import Mathlib
import Definitions.hex_db.hex_84.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniqueCompatibleSectionExpansionIntegralFr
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


