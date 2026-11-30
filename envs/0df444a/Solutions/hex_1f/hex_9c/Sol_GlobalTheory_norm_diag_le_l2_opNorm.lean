-- Prove2me | solution 1 for GlobalTheory.norm_diag_le_l2_opNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:26:26.05615+00:00
-- url     : https://prove2.me/submissions/dc3034ce-3118-422f-abed-e459fdf1d0d5

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Theorems.hex_0b.hex_80.Thm_GlobalTheory_norm_dotProduct_mulVec_star_le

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
theorem _root_.solution (A : Matrix n n ℂ) (k : n) : ‖A k k‖ ≤ ‖A‖ := by
  have h := norm_dotProduct_mulVec_star_le A (Pi.single k 1)
  have h1 : ∑ l, ‖(Pi.single k 1 : n → ℂ) l‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single k] <;> simp +contextual [Pi.single_apply]
  rw [h1] at h
  simpa [← Pi.single_star] using h
end GlobalTheory
