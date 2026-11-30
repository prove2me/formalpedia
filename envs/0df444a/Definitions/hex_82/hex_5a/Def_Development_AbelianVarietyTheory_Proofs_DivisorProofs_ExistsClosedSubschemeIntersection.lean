-- Prove2me | Definitions.hex_82.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedSubschemeIntersection
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedSubschemeIntersection
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T12:24:56.167202+00:00
-- url     : https://prove2.me/theorems/825a4235-1a39-4c07-8662-cefeb7df77fd
-- title:
--   Exists Closed Subscheme Intersection
-- statement:
--   Definitions and structural lemmas for Exists Closed Subscheme Intersection, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClosedSubschemeIntersection.lean

import Mathlib
import Definitions.hex_6e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomProdPow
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
open GlobalTheory.EndLoc GlobalTheory.ActFin
open scoped CategoryTheory.Obj
namespace GlobalTheory
end GlobalTheory


