-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_ThetaInvolution_aux11__0c3940c41e2b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T20:28:44.012689+00:00
-- url     : https://prove2.me/submissions/177b298c-fa76-412a-baff-a886f12ffb82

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

namespace UpperTheory.Reformulated.B.ThetaInvolution.aux11
theorem _root_.solution.{u_1} :
    ∀ (m : ℕ) (R : Type u_1) [inst : CommRing R],
      (if (1 : ℤˣ) = (1 : ℤˣ) then (1 : MulAut (GL (Fin m) R)) else UpperTheory.Reformulated.B.ThetaInvolution.thetaAut m R) =
        (1 : MulAut (GL (Fin m) R)) := by
  intro m R _
  exact if_pos rfl
end UpperTheory.Reformulated.B.ThetaInvolution.aux11
