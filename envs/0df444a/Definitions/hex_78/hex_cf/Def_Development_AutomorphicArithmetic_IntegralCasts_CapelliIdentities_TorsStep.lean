-- Prove2me | Definitions.hex_78.hex_cf.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TorsStep
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TorsStep
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:00:22.075008+00:00
-- url     : https://prove2.me/theorems/78cf1681-0650-47ee-82d1-1212972aa373
-- title:
--   Tors Step
-- statement:
--   Definitions and structural lemmas for Tors Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/TorsStep.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable def UpperTheory.Reformulated.B.Qf15.CardLe :
    Type → ℕ → Prop :=
    fun (M : Type) (B : ℕ) ↦ Finite M ∧ Nat.card M ≤ B
noncomputable def UpperTheory.Reformulated.B.Qf15.TorsLe :
    (M : Type) → [AddCommGroup M] → ℕ → Prop :=
    fun (M : Type) [AddCommGroup M] (B : ℕ) ↦ Finite ↥(AddCommGroup.torsion M) ∧ Nat.card ↥(AddCommGroup.torsion M) ≤ B


