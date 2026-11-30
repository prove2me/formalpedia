-- Prove2me | Definitions.hex_d4.hex_42.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeSupAddStatement
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeSupAddStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:42:20.853823+00:00
-- url     : https://prove2.me/theorems/d4429e99-dc06-5c48-8b64-e880f9584c9e
-- title:
--   Field Size Sup Add Statement
-- statement:
--   Definitions and structural lemmas for Field Size Sup Add Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/FieldSizeSupAddStatement.lean

import Mathlib
import Definitions.hex_9c.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeSupAdd
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FieldSize
open scoped IntermediateField nonZeroDivisors


