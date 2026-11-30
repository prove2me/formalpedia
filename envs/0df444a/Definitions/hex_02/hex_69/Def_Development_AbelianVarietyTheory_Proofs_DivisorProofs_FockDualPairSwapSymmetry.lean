-- Prove2me | Definitions.hex_02.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDualPairSwapSymmetry
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDualPairSwapSymmetry
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T08:33:03.1642+00:00
-- url     : https://prove2.me/theorems/0269dd36-2f71-5539-b7f5-f4074259bb3e
-- title:
--   Fock Dual Pair Swap Symmetry
-- statement:
--   Definitions and structural lemmas for Fock Dual Pair Swap Symmetry, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockDualPairSwapSymmetry.lean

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
noncomputable section
namespace GlobalTheory.FockSwap
variable {p q r s : ℕ}
end GlobalTheory.FockSwap


