-- Prove2me | solution 1 for GlobalTheory.posDef_neg_submatrix_diagonal_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:01:23.350285+00:00
-- url     : https://prove2.me/submissions/492a0804-2811-4ab8-bafe-60f49f77b89e

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Theorems.hex_93.hex_fb.Thm_GlobalTheory_posDef_submatrix_diagonal_add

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
theorem _root_.solution {j : n → ℂ} {E : Matrix n n ℂ} (hE : E.IsHermitian)
    (hE1 : ‖E‖ < 1) {e : m → n} (he : Function.Injective e) (hj : ∀ a, j (e a) = -1) :
    (-(diagonal j + E).submatrix e e).PosDef := by
  have h := posDef_submatrix_diagonal_add (j := -j) hE.neg (by rwa [norm_neg]) he
    fun a => by simp [hj]
  convert h using 1
  ext a b
  by_cases hab : e a = e b <;> simp [diagonal_apply, hab, add_comm]
end GlobalTheory
