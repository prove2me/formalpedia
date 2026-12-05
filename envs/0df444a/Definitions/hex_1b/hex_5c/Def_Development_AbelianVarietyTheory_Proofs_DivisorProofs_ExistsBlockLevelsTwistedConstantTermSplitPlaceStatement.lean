-- Prove2me | Definitions.hex_1b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockLevelsTwistedConstantTermSplitPlaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockLevelsTwistedConstantTermSplitPlaceStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T22:54:01.426321+00:00
-- url     : https://prove2.me/theorems/1b5c0e88-995d-5eae-a8bb-a1648933a951
-- title:
--   Exists Block Levels Twisted Constant Term Split Place Statement
-- statement:
--   Definitions and structural lemmas for Exists Block Levels Twisted Constant Term Split Place Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBlockLevelsTwistedConstantTermSplitPlaceStatement.lean

import Mathlib
import Definitions.hex_e1.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockLevelsTwistedConstantTermSplitPlace
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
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


