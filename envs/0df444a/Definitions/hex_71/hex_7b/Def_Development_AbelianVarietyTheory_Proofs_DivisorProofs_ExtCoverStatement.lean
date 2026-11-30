-- Prove2me | Definitions.hex_71.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtCoverStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtCoverStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T12:50:00.145936+00:00
-- url     : https://prove2.me/theorems/717b95f9-ddaa-406e-b41c-a9a1e42e4f19
-- title:
--   Ext Cover Statement
-- statement:
--   Definitions and structural lemmas for Ext Cover Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtCoverStatement.lean

import Mathlib
import Definitions.hex_23.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtCover
import Mathlib
import Definitions.hex_c4.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfGroupPullbackDataBase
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


