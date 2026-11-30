-- Prove2me | Definitions.hex_9b.hex_00.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormDetLe
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormDetLe
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T11:55:23.42532+00:00
-- url     : https://prove2.me/theorems/9b00cf2a-426a-4330-b8f8-4cdea4d0073f
-- title:
--   Norm Det Le
-- statement:
--   Definitions and structural lemmas for Norm Det Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/NormDetLe.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
@[reducible] noncomputable def UpperTheory.Reformulated.B.Qh58.Qbar :
    (l : ℕ) → [Fact (Nat.Prime l)] → Type :=
    fun (l : ℕ) [Fact (Nat.Prime l)] ↦ PadicAlgCl l


