-- Prove2me | Definitions.hex_02.hex_15.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonDenom
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonDenom
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T11:53:53.5656+00:00
-- url     : https://prove2.me/theorems/0215d639-3831-4a93-a588-791190fa25f3
-- title:
--   Common Denom
-- statement:
--   Definitions and structural lemmas for Common Denom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CommonDenom.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable def UpperTheory.Reformulated.B.Qn19.AIC :
    (A : Type) → [CommRing A] → Prop :=
    fun (A : Type) [CommRing A] ↦
      ∀ (p : Polynomial A), p.Monic → (0 : ℕ) < p.natDegree → ∃ (a : A), Polynomial.eval a p = (0 : A)


