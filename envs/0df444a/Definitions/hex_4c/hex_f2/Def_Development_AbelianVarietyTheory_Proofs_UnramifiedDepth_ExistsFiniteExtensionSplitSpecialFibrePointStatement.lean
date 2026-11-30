-- Prove2me | Definitions.hex_4c.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsFiniteExtensionSplitSpecialFibrePointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsFiniteExtensionSplitSpecialFibrePointStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:11:02.057172+00:00
-- url     : https://prove2.me/theorems/4cf2295d-0d57-57e5-bbf2-c5e5d8507bf5
-- title:
--   Exists Finite Extension Split Special Fibre Point Statement
-- statement:
--   Definitions and structural lemmas for Exists Finite Extension Split Special Fibre Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsFiniteExtensionSplitSpecialFibrePointStatement.lean

import Mathlib
import Definitions.hex_2d.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsFiniteExtensionSplitSpecialFibrePoint
import Definitions.hex_ca.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubWeilOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj


