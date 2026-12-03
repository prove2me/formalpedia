-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_ThetaInvolution_aux2__d8379a124b6f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T20:28:58.557803+00:00
-- url     : https://prove2.me/submissions/90fbc007-4f4b-47e3-b725-d2c9c579b29d

import Mathlib
import Definitions.hex_b3.hex_d3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ThetaInvolution

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.ThetaInvolution.aux2
theorem _root_.solution.{u_1} :
    ∀ {R : Type u_1} [inst : CommRing R] (m : ℕ),
      UpperTheory.Reformulated.B.ThetaInvolution.Jmat R m * UpperTheory.Reformulated.B.ThetaInvolution.Jmat R m = (1 : Matrix (Fin m) (Fin m) R) := by
  intro R _ m
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
  · simp only [UpperTheory.Reformulated.B.ThetaInvolution.Jmat, Matrix.one_apply, if_true, one_mul, Fin.rev_rev]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg (fun e => h e.symm), if_neg h]
  · intro k _ hk
    simp [UpperTheory.Reformulated.B.ThetaInvolution.Jmat, hk]
  · intro h; exact absurd (Finset.mem_univ _) h
end UpperTheory.Reformulated.B.ThetaInvolution.aux2
