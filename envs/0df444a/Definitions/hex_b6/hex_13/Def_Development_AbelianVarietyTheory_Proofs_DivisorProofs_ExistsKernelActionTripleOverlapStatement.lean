-- Prove2me | Definitions.hex_b6.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKernelActionTripleOverlapStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKernelActionTripleOverlapStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T06:27:03.656936+00:00
-- url     : https://prove2.me/theorems/b6136a75-57c1-5009-a5a0-e998d0ca395c
-- title:
--   Exists Kernel Action Triple Overlap Statement
-- statement:
--   Definitions and structural lemmas for Exists Kernel Action Triple Overlap Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKernelActionTripleOverlapStatement.lean

import Mathlib
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKernelActionTripleOverlap
import Definitions.hex_24.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CharKer


