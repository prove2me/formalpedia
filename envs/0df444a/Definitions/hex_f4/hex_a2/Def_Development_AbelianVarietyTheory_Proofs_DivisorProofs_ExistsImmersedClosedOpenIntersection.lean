-- Prove2me | Definitions.hex_f4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsImmersedClosedOpenIntersection
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsImmersedClosedOpenIntersection
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:41:30.024057+00:00
-- url     : https://prove2.me/theorems/f4a2fa04-cabf-4a65-8df0-cb35446fe46c
-- title:
--   Exists Immersed Closed Open Intersection
-- statement:
--   Definitions and structural lemmas for Exists Immersed Closed Open Intersection, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsImmersedClosedOpenIntersection.lean

import Definitions.hex_c8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv


