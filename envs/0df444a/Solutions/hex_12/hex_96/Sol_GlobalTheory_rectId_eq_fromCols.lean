-- Prove2me | solution 1 for GlobalTheory.rectId_eq_fromCols
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:30:10.36185+00:00
-- url     : https://prove2.me/submissions/e38b9445-fce7-4105-9bfc-7b55931e05ee

import Mathlib
import Definitions.hex_9f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryConjugateMatrixFamily

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (R : Type) [Semiring R] (N r : ℕ) :
    (Matrix.of fun (j : Fin N) (k : Fin (N + r)) => if (j : ℕ) = (k : ℕ) then (1 : R) else 0)
      = (Matrix.fromCols (1 : Matrix (Fin N) (Fin N) R) (0 : Matrix (Fin N) (Fin r) R)).submatrix
          id finSumFinEquiv.symm := by
  ext j k
  obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective k
  rcases k with k | k
  · simp [Matrix.one_apply, Fin.ext_iff]
  · have := j.2
    have h : (j : ℕ) ≠ N + k := by omega
    simp [h]
end GlobalTheory
