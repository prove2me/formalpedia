-- Prove2me | Definitions.hex_af.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackDescentSquarePairToOpenSquareStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackDescentSquarePairToOpenSquareStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:51:15.741159+00:00
-- url     : https://prove2.me/theorems/af5685d5-b566-5a49-848f-5a9bbaff02bd
-- title:
--   Is Pullback Descent Square Pair To Open Square Statement
-- statement:
--   Definitions and structural lemmas for Is Pullback Descent Square Pair To Open Square Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPullbackDescentSquarePairToOpenSquareStatement.lean

import Mathlib
import Definitions.hex_7f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackDescentSquarePairToOpenSquare
import Definitions.hex_4b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairUOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum


