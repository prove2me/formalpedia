-- Prove2me | Definitions.hex_b1.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothNeighbourhoodTranslatesCoverGroupStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothNeighbourhoodTranslatesCoverGroupStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:34:34.57717+00:00
-- url     : https://prove2.me/theorems/b11b0c0a-2593-500b-8c58-0e7a5f741d4b
-- title:
--   Smooth Neighbourhood Translates Cover Group Statement
-- statement:
--   Definitions and structural lemmas for Smooth Neighbourhood Translates Cover Group Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothNeighbourhoodTranslatesCoverGroupStatement.lean

import Mathlib
import Definitions.hex_bf.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothNeighbourhoodTranslatesCoverGroup
import Definitions.hex_ab.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSome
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


