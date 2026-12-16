-- Prove2me | Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedExpansionMulOfMemberProductsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedExpansionMulOfMemberProductsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:12:55.271196+00:00
-- url     : https://prove2.me/theorems/4d4919be-7b2b-5087-b1ec-71ca20334c90
-- title:
--   Twisted Expansion Mul Of Member Products Statement
-- statement:
--   Definitions and structural lemmas for Twisted Expansion Mul Of Member Products Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedExpansionMulOfMemberProductsStatement.lean

import Mathlib
import Definitions.hex_7c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedExpansionMulOfMemberProducts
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


