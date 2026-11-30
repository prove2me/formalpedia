-- Prove2me | Definitions.hex_a2.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeMonotoneStatement
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeMonotoneStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:26:26.579055+00:00
-- url     : https://prove2.me/theorems/a265c34e-0edf-5f89-9455-99bb78d85f8d
-- title:
--   Field Size Monotone Statement
-- statement:
--   Definitions and structural lemmas for Field Size Monotone Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/FieldSizeMonotoneStatement.lean

import Mathlib
import Definitions.hex_c7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeMonotone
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


