-- Prove2me | Definitions.hex_32.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IofAdd
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IofAdd
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:40:35.461353+00:00
-- url     : https://prove2.me/theorems/32e2af45-88b6-4a88-98d9-8f2004a44c3d
-- title:
--   Iof Add
-- statement:
--   Definitions and structural lemmas for Iof Add, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IofAdd.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
@[reducible] noncomputable def UpperTheory.Reformulated.B.Qk7.Om :
    (l : ℕ) → [Fact (Nat.Prime l)] → Type :=
    fun (l : ℕ) [Fact (Nat.Prime l)] ↦ PadicAlgCl l


