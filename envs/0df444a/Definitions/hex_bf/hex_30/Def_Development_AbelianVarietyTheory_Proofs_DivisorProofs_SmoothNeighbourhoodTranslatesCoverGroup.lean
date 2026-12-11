-- Prove2me | Definitions.hex_bf.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothNeighbourhoodTranslatesCoverGroup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothNeighbourhoodTranslatesCoverGroup
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:47:27.573994+00:00
-- url     : https://prove2.me/theorems/bf3092f4-0027-51ea-80cd-82193348639e
-- title:
--   Smooth Neighbourhood Translates Cover Group
-- statement:
--   Definitions and structural lemmas for Smooth Neighbourhood Translates Cover Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothNeighbourhoodTranslatesCoverGroup.lean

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
namespace GlobalTheory.Mum
end GlobalTheory.Mum


