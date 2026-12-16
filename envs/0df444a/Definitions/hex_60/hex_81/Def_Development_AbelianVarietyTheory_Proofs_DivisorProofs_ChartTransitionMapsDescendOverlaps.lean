-- Prove2me | Definitions.hex_60.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartTransitionMapsDescendOverlaps
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartTransitionMapsDescendOverlaps
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:15:41.859682+00:00
-- url     : https://prove2.me/theorems/6081f56c-e0b5-5f6f-8a95-c9263794d2a4
-- title:
--   Chart Transition Maps Descend Overlaps
-- statement:
--   Definitions and structural lemmas for Chart Transition Maps Descend Overlaps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartTransitionMapsDescendOverlaps.lean

import Mathlib
import Definitions.hex_ab.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSome
import Definitions.hex_dd.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentOfEqualisedProperCoverNormalStatement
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


