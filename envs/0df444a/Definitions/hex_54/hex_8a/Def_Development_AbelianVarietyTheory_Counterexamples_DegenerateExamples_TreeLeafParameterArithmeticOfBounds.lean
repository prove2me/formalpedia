-- Prove2me | Definitions.hex_54.hex_8a.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_TreeLeafParameterArithmeticOfBounds
-- name    : Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_TreeLeafParameterArithmeticOfBounds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T04:58:58.130716+00:00
-- url     : https://prove2.me/theorems/548ab829-5074-4920-9918-e02a024808e2
-- title:
--   Tree Leaf Parameter Arithmetic Of Bounds
-- statement:
--   Definitions and structural lemmas for Tree Leaf Parameter Arithmetic Of Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/DegenerateExamples/TreeLeafParameterArithmeticOfBounds.lean

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Indef Formalism.L2.Indef.Tree NumberField
noncomputable section
namespace GlobalTheory.SizeLeafCheck
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}
def degenerate (O : FunData K Df) : FunData K Df :=
  { O with S0 := ∅, g1 := 0, g2 := 0, pd := 0, pd' := 0, dE := 0, Bw := 1 }
end GlobalTheory.SizeLeafCheck


