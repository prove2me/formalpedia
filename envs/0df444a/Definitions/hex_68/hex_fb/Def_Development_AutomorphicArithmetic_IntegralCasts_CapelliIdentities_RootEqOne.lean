-- Prove2me | Definitions.hex_68.hex_fb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RootEqOne
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RootEqOne
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:42:25.037801+00:00
-- url     : https://prove2.me/theorems/68fb79e4-edf9-4446-a2af-023deae4bd8d
-- title:
--   Root Eq One
-- statement:
--   Definitions and structural lemmas for Root Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/RootEqOne.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
@[reducible] noncomputable def UpperTheory.Reformulated.B.Qe14.Om :
    (l : ℕ) → [Fact (Nat.Prime l)] → Type :=
    fun (l : ℕ) [Fact (Nat.Prime l)] ↦ PadicAlgCl l


