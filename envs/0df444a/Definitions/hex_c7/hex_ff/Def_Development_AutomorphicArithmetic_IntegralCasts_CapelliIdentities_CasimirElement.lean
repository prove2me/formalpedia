-- Prove2me | Definitions.hex_c7.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CasimirElement
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CasimirElement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T11:54:30.24685+00:00
-- url     : https://prove2.me/theorems/c7ff3efa-323a-5288-b025-0acfc00d9ac7
-- title:
--   Casimir Element
-- statement:
--   Definitions and structural lemmas for Casimir Element, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CasimirElement.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable def UpperTheory.Reformulated.B.CasimirElement.casC :
    {n : ℕ} → (Fin n → ℂ) → ℂ :=
    fun {n : ℕ} (τ : Fin n → ℂ) ↦
      ∑ a : Fin n, τ a ^ (2 : ℕ) + ∑ a : Fin n, ∑ b : Fin n, if a < b then τ a - τ b else (0 : ℂ)
namespace YgaHelp
end YgaHelp


