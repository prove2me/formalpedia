-- Prove2me | solution 1 for GlobalTheory.l2_opNorm_submatrix_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:36:15.640056+00:00
-- url     : https://prove2.me/submissions/1daa6ee5-6b39-48f3-bf3d-a31987bb9c71

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Theorems.hex_4c.hex_b1.Thm_GlobalTheory_l2_opNorm_one_le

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
theorem _root_.solution (A : Matrix n n ℂ) {e : m → n} (he : Function.Injective e) :
    ‖A.submatrix e e‖ ≤ ‖A‖ := by
  set P : Matrix n m ℂ := (1 : Matrix n n ℂ).submatrix id e with hP
  have hPP : Pᴴ * P = 1 := by
    ext a b
    simp [hP, mul_apply, one_apply, he.eq_iff]
  have hA : A.submatrix e e = Pᴴ * A * P := by
    ext a b
    simp [hP, mul_apply, one_apply]
  have hn : ‖P‖ ≤ 1 := by
    have := l2_opNorm_conjTranspose_mul_self P
    rw [hPP] at this
    have h1 := l2_opNorm_one_le (n := m)
    nlinarith [norm_nonneg P]
  rw [hA]
  have h1 := l2_opNorm_mul (Pᴴ * A) P
  have h2 := l2_opNorm_mul Pᴴ A
  rw [l2_opNorm_conjTranspose] at h2
  have h3 := norm_nonneg A
  have h4 := norm_nonneg (Pᴴ * A)
  nlinarith [norm_nonneg P]
end GlobalTheory
