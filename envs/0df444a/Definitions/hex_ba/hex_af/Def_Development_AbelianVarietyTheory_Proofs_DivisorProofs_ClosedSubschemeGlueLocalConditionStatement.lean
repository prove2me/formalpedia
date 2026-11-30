-- Prove2me | Definitions.hex_ba.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubschemeGlueLocalConditionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubschemeGlueLocalConditionStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T12:49:50.486922+00:00
-- url     : https://prove2.me/theorems/baafb19b-af18-4268-af1c-7e9bcc8c56ee
-- title:
--   Closed Subscheme Glue Local Condition Statement
-- statement:
--   Definitions and structural lemmas for Closed Subscheme Glue Local Condition Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedSubschemeGlueLocalConditionStatement.lean

import Mathlib
import Definitions.hex_7e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubschemeGlueLocalCondition
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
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


