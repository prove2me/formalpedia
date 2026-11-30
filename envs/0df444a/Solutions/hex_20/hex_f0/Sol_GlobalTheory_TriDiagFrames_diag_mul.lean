-- Prove2me | solution 1 for GlobalTheory.TriDiagFrames.diag_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:25:05.770547+00:00
-- url     : https://prove2.me/submissions/ce1ecb0a-9e5f-4df0-b81f-03f95c9486f3

import Mathlib
import Definitions.hex_91.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockTriangularIntegralGramUnitDet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.TriDiagFrames
variable {K : Type} [Field K]
namespace GlobalTheory.TriDiagFrames
theorem _root_.solution {N : ℕ} (A B : Matrix (Fin N) (Fin N) K) (hA : A.BlockTriangular id)
    (hB : B.BlockTriangular id) (i : Fin N) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h | h
    · rw [@hA i j h, zero_mul]
    · rw [@hB j i h, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h
end GlobalTheory.TriDiagFrames
