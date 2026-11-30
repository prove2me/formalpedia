-- Prove2me | solution 1 for GlobalTheory.NilpExpLog.derivative_logPoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:09:20.343734+00:00
-- url     : https://prove2.me/submissions/b39607b2-3719-411f-b17e-300b3993add0

import Mathlib
import Definitions.hex_77.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentExpLogSeries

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
    derivative (logPoly D) = ∑ j ∈ range D, (-X : ℚ[X]) ^ j := by
  rw [logPoly, derivative_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [derivative_C_mul_X_pow, Nat.add_sub_cancel, neg_pow (X : ℚ[X]) j,
    show ((-1 : ℚ[X])) ^ j = C ((-1 : ℚ) ^ j) by simp]
  · congr 2
    push_cast
    field_simp
end GlobalTheory.NilpExpLog
