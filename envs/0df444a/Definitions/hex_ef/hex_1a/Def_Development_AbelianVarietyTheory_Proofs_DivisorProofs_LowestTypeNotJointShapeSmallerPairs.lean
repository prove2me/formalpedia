-- Prove2me | Definitions.hex_ef.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestTypeNotJointShapeSmallerPairs
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestTypeNotJointShapeSmallerPairs
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T07:57:26.634417+00:00
-- url     : https://prove2.me/theorems/ef1aae3a-32d8-4dfd-b08e-5f3b08b0966d
-- title:
--   Lowest Type Not Joint Shape Smaller Pairs
-- statement:
--   Definitions and structural lemmas for Lowest Type Not Joint Shape Smaller Pairs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean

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
namespace GlobalTheory.LowestTypeDrop
def rl (S O : List ℚ) (x : ℚ) : ℚ :=
  ((O.countP (fun e => decide (e < x)) : ℚ) - (O.countP (fun e => decide (x < e)) : ℚ)) / 2 -
  ((S.countP (fun e => decide (e < x)) : ℚ) - (S.countP (fun e => decide (x < e)) : ℚ)) / 2
end GlobalTheory.LowestTypeDrop


