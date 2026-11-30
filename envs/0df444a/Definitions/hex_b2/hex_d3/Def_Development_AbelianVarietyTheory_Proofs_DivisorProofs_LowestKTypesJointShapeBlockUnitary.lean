-- Prove2me | Definitions.hex_b2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockUnitary
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockUnitary
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T07:46:41.258676+00:00
-- url     : https://prove2.me/theorems/b2d31b3b-174c-453e-932c-60d277fa2815
-- title:
--   Lowest KTypes Joint Shape Block Unitary
-- statement:
--   Definitions and structural lemmas for Lowest KTypes Joint Shape Block Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
namespace GlobalTheory.LowestTypes
def below (l : List ℚ) (v : ℚ) : ℚ := (l.map fun e => if e < v then (1 : ℚ) else 0).sum
def above (l : List ℚ) (v : ℚ) : ℚ := (l.map fun e => if v < e then (1 : ℚ) else 0).sum
end GlobalTheory.LowestTypes


