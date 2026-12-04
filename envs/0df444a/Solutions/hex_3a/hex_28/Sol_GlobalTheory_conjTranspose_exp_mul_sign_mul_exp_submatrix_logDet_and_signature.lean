-- Prove2me | solution 1 for GlobalTheory.conjTranspose_exp_mul_sign_mul_exp_submatrix_logDet_and_signature
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:32:05.343729+00:00
-- url     : https://prove2.me/submissions/838527bc-d7c5-46a3-97dc-18ce864cb062

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Theorems.hex_6b.hex_e9.Thm_GlobalTheory_conjTranspose_mul_diagonal_mul_eq_transpose
import Theorems.hex_f0.hex_d7.Thm_GlobalTheory_isHermitian_transpose_mul_sign_mul_map_star
import Theorems.hex_11.hex_03.Thm_GlobalTheory_l2_opNorm_conjTranspose_exp_mul_sign_mul_exp_sub_le
import Theorems.hex_4c.hex_97.Thm_GlobalTheory_signature_submatrix_of_norm_sub_sign_lt_one
import Theorems.hex_c0.hex_14.Thm_GlobalTheory_gram_exp_submatrix_logDet_and_signature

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
    (hj : ∀ k, j k = 1 ∨ j k = -1)
    {u : Matrix n n ℂ} (hu0 : ∀ k, u k k = 0) {ρ : ℝ} (hu : ‖u‖ ≤ ρ) (hρ : ρ ≤ 1 / 10)
    {e : m → n} (he : Function.Injective e) {B : Matrix m m ℂ}
    (hB : B = ((exp u)ᴴ * diagonal j * exp u).submatrix e e) :
    B.det ≠ 0 ∧ |Real.log ‖B.det‖| ≤ 11 * Fintype.card n * ρ ^ 2 ∧
    (∃ hH : B.IsHermitian,
      (Finset.univ.filter fun a => 0 < hH.eigenvalues a).card =
        (Finset.univ.filter fun a => j (e a) = 1).card ∧
      (Finset.univ.filter fun a => hH.eigenvalues a < 0).card =
        (Finset.univ.filter fun a => j (e a) = -1).card) ∧
    ((∀ a, j (e a) = 1) → B.PosDef) ∧ ((∀ a, j (e a) = -1) → (-B).PosDef) := by
  subst hB
  obtain ⟨h1, h2, -⟩ := gram_exp_submatrix_logDet_and_signature hj hu0 hu hρ he rfl
  have hH : ((exp u)ᴴ * diagonal j * exp u).IsHermitian := by
    rw [conjTranspose_mul_diagonal_mul_eq_transpose]
    exact (isHermitian_transpose_mul_sign_mul_map_star hj _).transpose
  obtain ⟨-, -, h5, h6, h7, h8⟩ := signature_submatrix_of_norm_sub_sign_lt_one hj hH
    ((l2_opNorm_conjTranspose_exp_mul_sign_mul_exp_sub_le hj hu hρ).trans_lt (by linarith)) he
  have hd : (((exp u)ᴴ * diagonal j * exp u).submatrix e e).det =
      (((exp u)ᵀ * diagonal j * (exp u).map star).submatrix e e).det := by
    rw [conjTranspose_mul_diagonal_mul_eq_transpose, ← transpose_submatrix, det_transpose]
  rw [hd]
  exact ⟨h1, h2, ⟨_, h5, h6⟩, h7, h8⟩
end GlobalTheory
