-- Prove2me | Definitions.hex_a1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueWitStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueWitStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T04:21:58.53088+00:00
-- url     : https://prove2.me/theorems/a12ec5c6-5c42-5d99-8f1f-7fc1c8c84eaa
-- title:
--   Glue Wit Statement
-- statement:
--   Definitions and structural lemmas for Glue Wit Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlueWitStatement.lean

import Mathlib
import Definitions.hex_0d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueWit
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


