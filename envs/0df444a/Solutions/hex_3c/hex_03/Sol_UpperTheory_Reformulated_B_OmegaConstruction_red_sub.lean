-- Prove2me | solution 1 for UpperTheory.Reformulated.B.OmegaConstruction.red_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:30:38.790065+00:00
-- url     : https://prove2.me/submissions/95dbb273-ef94-47d8-96fe-f94f1b59e312

import Mathlib
import Definitions.hex_9a.hex_e9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_OmegaConstruction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.OmegaConstruction
theorem _root_.solution :
    ∀ {O : Type} [inst : CommRing O] [inst_1 : IsLocalRing O] {n : ℕ} (m : ℕ) (A B : Matrix (Fin n) (Fin n) O),
      UpperTheory.Reformulated.B.OmegaConstruction.red m (A - B) = UpperTheory.Reformulated.B.OmegaConstruction.red m A - UpperTheory.Reformulated.B.OmegaConstruction.red m B := by
  intro O _ _ n m A B
  ext i j
  exact map_sub (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ m)) (A i j) (B i j)
end UpperTheory.Reformulated.B.OmegaConstruction
