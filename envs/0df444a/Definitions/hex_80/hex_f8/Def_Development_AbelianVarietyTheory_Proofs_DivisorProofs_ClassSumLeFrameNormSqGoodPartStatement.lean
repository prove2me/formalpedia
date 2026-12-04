-- Prove2me | Definitions.hex_80.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumLeFrameNormSqGoodPartStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumLeFrameNormSqGoodPartStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T14:02:20.33269+00:00
-- url     : https://prove2.me/theorems/80f8bda7-9bdb-5a11-88a8-0d4f78a86c79
-- title:
--   Class Sum Le Frame Norm Sq Good Part Statement
-- statement:
--   Definitions and structural lemmas for Class Sum Le Frame Norm Sq Good Part Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassSumLeFrameNormSqGoodPartStatement.lean

import Mathlib
import Definitions.hex_70.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumLeFrameNormSqGoodPart
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Matrix
open scoped ComplexOrder


