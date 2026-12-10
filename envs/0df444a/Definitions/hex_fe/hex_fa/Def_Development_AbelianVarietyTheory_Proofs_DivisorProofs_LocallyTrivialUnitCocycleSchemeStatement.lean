-- Prove2me | Definitions.hex_fe.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyTrivialUnitCocycleSchemeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyTrivialUnitCocycleSchemeStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T06:16:26.200362+00:00
-- url     : https://prove2.me/theorems/fefaa3f9-3673-5e17-9091-a4a77c79c4aa
-- title:
--   Locally Trivial Unit Cocycle Scheme Statement
-- statement:
--   Definitions and structural lemmas for Locally Trivial Unit Cocycle Scheme Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyTrivialUnitCocycleSchemeStatement.lean

import Mathlib
import Definitions.hex_eb.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyTrivialUnitCocycleScheme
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


