-- Prove2me | Definitions.hex_95.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedRelationMulOfRelatedPairsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedRelationMulOfRelatedPairsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:22:56.13214+00:00
-- url     : https://prove2.me/theorems/95cbcb4f-943f-5efa-9f55-dd7868e6c840
-- title:
--   Twisted Relation Mul Of Related Pairs Statement
-- statement:
--   Definitions and structural lemmas for Twisted Relation Mul Of Related Pairs Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedRelationMulOfRelatedPairsStatement.lean

import Mathlib
import Definitions.hex_10.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedRelationMulOfRelatedPairs
import Definitions.hex_ed.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOneBis
import Definitions.hex_d0.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.TwFam


