-- Prove2me | solution 1 for GlobalTheory.submatrix_eq_diagonal_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:21:00.581895+00:00
-- url     : https://prove2.me/submissions/5e32378b-69b1-4e6b-bcfd-03f61728f6ee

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
open NormedSpace
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
omit [Fintype m] [Fintype n]
namespace GlobalTheory
theorem _root_.solution (j : n → ℂ) (G : Matrix n n ℂ) {e : m → n}
    (he : Function.Injective e) :
    G.submatrix e e = diagonal (j ∘ e) + (G - diagonal j).submatrix e e := by
  ext a b
  simp [diagonal_apply, he.eq_iff]
end GlobalTheory
