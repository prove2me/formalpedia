-- Prove2me | solution 1 for GlobalTheory.re_dotProduct_diagonal_add_neg_of_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:13:25.08259+00:00
-- url     : https://prove2.me/submissions/b4b72192-cff9-48e1-b806-d23f401d9e8c

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Theorems.hex_a5.hex_dd.Thm_GlobalTheory_re_dotProduct_diagonal_add_pos_of_support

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
theorem _root_.solution {j : n → ℂ} {E : Matrix n n ℂ} (hE : ‖E‖ < 1)
    {x : n → ℂ} (hx0 : x ≠ 0) (hx : ∀ k, x k ≠ 0 → j k = -1) :
    (x ⬝ᵥ (diagonal j + E) *ᵥ star x).re < 0 := by
  have h := re_dotProduct_diagonal_add_pos_of_support (j := -j) (E := -E) (by rwa [norm_neg]) hx0
    fun k hk => by simp [hx k hk]
  have h1 : diagonal (-j) + -E = -(diagonal j + E) := by
    rw [neg_add, diagonal_neg]
    rfl
  rw [h1, neg_mulVec, dotProduct_neg, Complex.neg_re] at h
  linarith
end GlobalTheory
