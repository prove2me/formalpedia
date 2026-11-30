-- Prove2me | Definitions.hex_cd.hex_2b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormEqOne
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormEqOne
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:40:48.499154+00:00
-- url     : https://prove2.me/theorems/cd2ba5b7-fcd5-5dbf-8216-0430d188e106
-- title:
--   Norm Eq One
-- statement:
--   Definitions and structural lemmas for Norm Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/NormEqOne.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
@[reducible] noncomputable def UpperTheory.Reformulated.B.Qk14.Qbar :
    (l : ℕ) → [Fact (Nat.Prime l)] → Type :=
    fun (l : ℕ) [Fact (Nat.Prime l)] ↦ PadicAlgCl l


