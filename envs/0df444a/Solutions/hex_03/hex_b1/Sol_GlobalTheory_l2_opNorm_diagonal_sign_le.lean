-- Prove2me | solution 1 for GlobalTheory.l2_opNorm_diagonal_sign_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:13:42.620045+00:00
-- url     : https://prove2.me/submissions/5eb47c5a-e8c7-4081-8472-7db95efaef77

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open GlobalTheory
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
namespace GlobalTheory
theorem _root_.solution {j : n → ℂ} (hj : ∀ k, j k = 1 ∨ j k = -1) :
    ‖(diagonal j : Matrix n n ℂ)‖ ≤ 1 := by
  rw [l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
  rcases hj k with h | h <;> simp [h]
end GlobalTheory
