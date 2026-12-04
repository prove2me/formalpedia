-- Prove2me | Definitions.hex_f9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumMetricEqGramAtInfinitePlaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumMetricEqGramAtInfinitePlaceStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T01:24:52.700814+00:00
-- url     : https://prove2.me/theorems/f93fb934-ba22-5089-a7ae-c9d508ac3b7d
-- title:
--   Class Sum Metric Eq Gram At Infinite Place Statement
-- statement:
--   Definitions and structural lemmas for Class Sum Metric Eq Gram At Infinite Place Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassSumMetricEqGramAtInfinitePlaceStatement.lean

import Mathlib
import Definitions.hex_fc.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumMetricEqGramAtInfinitePlace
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


