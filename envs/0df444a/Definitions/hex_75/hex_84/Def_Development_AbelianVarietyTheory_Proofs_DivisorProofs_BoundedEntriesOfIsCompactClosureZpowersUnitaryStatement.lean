-- Prove2me | Definitions.hex_75.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedEntriesOfIsCompactClosureZpowersUnitaryStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedEntriesOfIsCompactClosureZpowersUnitaryStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:03:05.55335+00:00
-- url     : https://prove2.me/theorems/7584f0d7-8da6-56a4-8ea9-00f18e401c1e
-- title:
--   Bounded Entries Of Is Compact Closure Zpowers Unitary Statement
-- statement:
--   Definitions and structural lemmas for Bounded Entries Of Is Compact Closure Zpowers Unitary Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedEntriesOfIsCompactClosureZpowersUnitaryStatement.lean

import Mathlib
import Definitions.hex_14.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedEntriesOfIsCompactClosureZpowersUnitary
import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_85.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPointsIntegralAlmostAll
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


