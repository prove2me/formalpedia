-- Prove2me | solution 1 for UpperTheory.Reformulated.B.UpperTriangularThreeDiagonalOfMul.diag_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:33:24.80219+00:00
-- url     : https://prove2.me/submissions/9dbe502d-a0de-45c2-a444-93a003dbbf3f

import Mathlib
import Definitions.hex_5b.hex_3e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DiagonalMultiplication

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.UpperTriangularThreeDiagonalOfMul
theorem _root_.solution :
    ∀ {R : Type} [inst : CommRing R]
    (X Y : Matrix (Fin (3 : ℕ)) (Fin (3 : ℕ)) R),
    (∀ (i j : Fin (3 : ℕ)), j < i → X i j = (0 : R)) →
      (∀ (i j : Fin (3 : ℕ)), j < i → Y i j = (0 : R)) → ∀ (a : Fin (3 : ℕ)), (X * Y) a a = X a a * Y a a := by
  intro R _ X Y hX hY a
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single a (fun b _ hb => ?_) (fun h => absurd (Finset.mem_univ a) h)
  rcases lt_or_gt_of_ne hb with h | h
  · rw [hX a b h, zero_mul]
  · rw [hY b a h, mul_zero]
end UpperTheory.Reformulated.B.UpperTriangularThreeDiagonalOfMul
