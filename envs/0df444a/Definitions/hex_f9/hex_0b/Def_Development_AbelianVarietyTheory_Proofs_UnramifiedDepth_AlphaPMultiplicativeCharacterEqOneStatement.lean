-- Prove2me | Definitions.hex_f9.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AlphaPMultiplicativeCharacterEqOneStatement
-- name    : Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AlphaPMultiplicativeCharacterEqOneStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T05:02:37.814597+00:00
-- url     : https://prove2.me/theorems/f90b66d1-1dcd-5452-b94e-12b04631844d
-- title:
--   Alpha PMultiplicative Character Eq One Statement
-- statement:
--   Definitions and structural lemmas for Alpha PMultiplicative Character Eq One Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/AlphaPMultiplicativeCharacterEqOneStatement.lean

import Mathlib
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AlphaPMultiplicativeCharacterEqOne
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


