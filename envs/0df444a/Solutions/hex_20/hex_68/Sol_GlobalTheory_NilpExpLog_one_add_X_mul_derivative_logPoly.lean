-- Prove2me | solution 1 for GlobalTheory.NilpExpLog.one_add_X_mul_derivative_logPoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:30:19.512764+00:00
-- url     : https://prove2.me/submissions/35560d41-f115-4c78-8452-a9b5b5cc61f8

import Mathlib
import Definitions.hex_77.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentExpLogSeries
import Theorems.hex_30.hex_01.Thm_GlobalTheory_NilpExpLog_derivative_logPoly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Finset
open GlobalTheory GlobalTheory.NilpExpLog
namespace GlobalTheory.NilpExpLog
theorem _root_.solution (D : ℕ) :
    (1 + X) * derivative (logPoly D) = 1 - (-X : ℚ[X]) ^ D := by
  rw [derivative_logPoly]
  have := geom_sum_mul (-X : ℚ[X]) D
  linear_combination (-1 : ℚ[X]) * this
end GlobalTheory.NilpExpLog
