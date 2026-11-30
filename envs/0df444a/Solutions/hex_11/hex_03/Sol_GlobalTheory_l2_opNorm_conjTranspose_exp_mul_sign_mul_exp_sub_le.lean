-- Prove2me | solution 1 for GlobalTheory.l2_opNorm_conjTranspose_exp_mul_sign_mul_exp_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:20:55.838452+00:00
-- url     : https://prove2.me/submissions/4beb0ad7-9432-4cae-bf55-4f959c7aedbb

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_l2_opNorm_transpose
import Theorems.hex_6b.hex_e9.Thm_GlobalTheory_conjTranspose_mul_diagonal_mul_eq_transpose
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_l2_opNorm_gram_exp_sub_le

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
open NormedSpace
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
namespace GlobalTheory
theorem _root_.solution {j : n → ℂ}
    (hj : ∀ k, j k = 1 ∨ j k = -1) {u : Matrix n n ℂ} {ρ : ℝ} (hu : ‖u‖ ≤ ρ) (hρ : ρ ≤ 1 / 10) :
    ‖(exp u)ᴴ * diagonal j * exp u - diagonal j‖ ≤ 2.3 * ρ := by
  rw [conjTranspose_mul_diagonal_mul_eq_transpose, ← l2_opNorm_transpose, transpose_sub,
    transpose_transpose, diagonal_transpose]
  exact l2_opNorm_gram_exp_sub_le hj hu hρ
end GlobalTheory
