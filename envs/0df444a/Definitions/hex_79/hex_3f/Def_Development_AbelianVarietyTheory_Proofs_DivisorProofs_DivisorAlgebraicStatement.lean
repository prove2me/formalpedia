-- Prove2me | Definitions.hex_79.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorAlgebraicStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorAlgebraicStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:43:11.582766+00:00
-- url     : https://prove2.me/theorems/793f8769-f5ab-5493-aff6-2fb9c7aed767
-- title:
--   Divisor Algebraic Statement
-- statement:
--   Definitions and structural lemmas for Divisor Algebraic Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorAlgebraicStatement.lean

import Mathlib
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula
open Finset
namespace GlobalTheory.NefComparisonAlg
open Formalism.MainNotions.WeightThresholdDefs
variable {D : D7} (V : DivX D) (P : Formalism.MainNotions.DIV.Align.PrinLev V)
end GlobalTheory.NefComparisonAlg


