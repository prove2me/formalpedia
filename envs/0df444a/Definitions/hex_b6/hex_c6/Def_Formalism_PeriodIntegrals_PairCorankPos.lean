-- Prove2me | Definitions.hex_b6.hex_c6.Def_Formalism_PeriodIntegrals_PairCorankPos
-- name    : Formalism_PeriodIntegrals_PairCorankPos
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T20:03:26.104115+00:00
-- url     : https://prove2.me/theorems/b6c6b6f9-2531-4b79-a052-0d925db84a69
-- title:
--   Pair Corank Pos
-- statement:
--   Definitions and structural lemmas for Pair Corank Pos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/PairCorankPos.lean

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace PI.PairCorankPos
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
def CorankPosG : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (S : HSpace E) (r k : ℕ),
    finrank E S.V = k + 2 * r + 1 →
    ∀ Λ : Submodule (𝓞 E) S.V, Submodule.IsLattice E Λ →
    ∀ (T T' : E) (F : LFlag S r T) (F' F'' : LFlag S r T') (β : S.V ≃ₗ[E] S.V),
      IsLift Λ F → IsLift Λ F' → Gval F F' ≠ 0 → 1 ≤ Formalism.MainNotions.S.Lat.s0 Λ F F' F'' β k
end PI.PairCorankPos


