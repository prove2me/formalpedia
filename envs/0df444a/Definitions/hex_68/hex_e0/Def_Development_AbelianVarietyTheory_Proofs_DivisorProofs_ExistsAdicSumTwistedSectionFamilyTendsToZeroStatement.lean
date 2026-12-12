-- Prove2me | Definitions.hex_68.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdicSumTwistedSectionFamilyTendsToZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdicSumTwistedSectionFamilyTendsToZeroStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:54:34.286221+00:00
-- url     : https://prove2.me/theorems/68e07833-a212-5cb8-bc4b-37bd57f97b9f
-- title:
--   Exists Adic Sum Twisted Section Family Tends To Zero Statement
-- statement:
--   Definitions and structural lemmas for Exists Adic Sum Twisted Section Family Tends To Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdicSumTwistedSectionFamilyTendsToZeroStatement.lean

import Mathlib
import Definitions.hex_0e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdicSumTwistedSectionFamilyTendsToZero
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


