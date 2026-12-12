-- Prove2me | Definitions.hex_51.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalEndomorphismPullsTorusCoordinateNormalisedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalEndomorphismPullsTorusCoordinateNormalisedStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:49:54.519037+00:00
-- url     : https://prove2.me/theorems/51a1f49a-dbc9-593e-8342-060236639d49
-- title:
--   Formal Endomorphism Pulls Torus Coordinate Normalised Statement
-- statement:
--   Definitions and structural lemmas for Formal Endomorphism Pulls Torus Coordinate Normalised Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalEndomorphismPullsTorusCoordinateNormalisedStatement.lean

import Mathlib
import Definitions.hex_27.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalEndomorphismPullsTorusCoordinateNormalised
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


