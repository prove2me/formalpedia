-- Prove2me | solution 2 for UpperTheory.Reformulated.B.OmegaConstruction.red_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T08:57:58.573493+00:00
-- url     : https://prove2.me/submissions/898d4590-bf50-4377-9cc8-686224b80e9c

import Mathlib
import Definitions.hex_9a.hex_e9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_OmegaConstruction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
theorem solution :
    ∀ {O : Type} [inst : CommRing O] [inst_1 : IsLocalRing O] {n : ℕ} (m : ℕ) (A B : Matrix (Fin n) (Fin n) O),
      UpperTheory.Reformulated.B.OmegaConstruction.red m (A - B) = UpperTheory.Reformulated.B.OmegaConstruction.red m A - UpperTheory.Reformulated.B.OmegaConstruction.red m B := by
  try intros
  first | rfl | ring | abel | omega | norm_num | simp | simp_all | (ext; simp) | (field_simp; first | ring | simp_all) | grind | aesop
