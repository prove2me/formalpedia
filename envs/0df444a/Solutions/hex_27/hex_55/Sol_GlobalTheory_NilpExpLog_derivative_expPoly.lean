-- Prove2me | solution 1 for GlobalTheory.NilpExpLog.derivative_expPoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:30:17.37132+00:00
-- url     : https://prove2.me/submissions/5a596f30-db2d-4332-ba19-f5590e58ebff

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
theorem _root_.solution (N : ℕ) :
    derivative (expPoly (N + 1)) = expPoly (N + 1) - C ((N.factorial : ℚ)⁻¹) * X ^ N := by
  have h1 : expPoly (N + 1) = expPoly N + C ((N.factorial : ℚ)⁻¹) * X ^ N := by
    rw [expPoly, sum_range_succ]; rfl
  rw [h1, add_sub_cancel_right, ← h1, expPoly, sum_range_succ', derivative_add, derivative_sum]
  simp only [derivative_C_mul_X_pow, pow_zero, mul_one, derivative_C, add_zero]
  rw [expPoly]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.add_sub_cancel]
  congr 2
  rw [Nat.factorial_succ]; push_cast
  field_simp
end GlobalTheory.NilpExpLog
