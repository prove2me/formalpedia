-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_H71_aux2__54230a877fb5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T21:32:33.513607+00:00
-- url     : https://prove2.me/submissions/7b2e9ad7-2139-4689-bdb5-dc4eb58ae7e8

import Mathlib
import Definitions.hex_94.hex_e9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MapTor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.H71.aux2
theorem _root_.solution.{u_1} :
    ∀ {R : Type u_1} [inst : CommRing R] (t : Rˣ),
      ((Matrix.diagonal fun (i : Fin (3 : ℕ)) ↦ (↑(t ^ UpperTheory.Reformulated.B.H71.wt1 i) : R)) *
          Matrix.diagonal fun (i : Fin (3 : ℕ)) ↦ (↑(t ^ UpperTheory.Reformulated.B.H71.wt1 i)⁻¹ : R)) =
        (1 : Matrix (Fin (3 : ℕ)) (Fin (3 : ℕ)) R) := by
  intro R _ t
  rw [Matrix.diagonal_mul_diagonal]
  simp only [Units.mul_inv, Matrix.diagonal_one]
end UpperTheory.Reformulated.B.H71.aux2
