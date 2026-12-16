-- Prove2me | Definitions.hex_f9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartTransitionMapsDescendOverlapsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartTransitionMapsDescendOverlapsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:35:54.080341+00:00
-- url     : https://prove2.me/theorems/f9928b6a-402e-543d-9729-7d422f10d5d3
-- title:
--   Chart Transition Maps Descend Overlaps Statement
-- statement:
--   Definitions and structural lemmas for Chart Transition Maps Descend Overlaps Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartTransitionMapsDescendOverlapsStatement.lean

import Mathlib
import Definitions.hex_60.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartTransitionMapsDescendOverlaps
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


