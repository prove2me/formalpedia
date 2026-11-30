-- Prove2me | Definitions.hex_80.hex_e1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RadFinAdjoinStable
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RadFinAdjoinStable
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:03:59.039905+00:00
-- url     : https://prove2.me/theorems/80e1dfa5-b410-44d9-b83c-2e066cd4f6b7
-- title:
--   Rad Fin Adjoin Stable
-- statement:
--   Definitions and structural lemmas for Rad Fin Adjoin Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/RadFinAdjoinStable.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable def UpperTheory.Reformulated.B.Qj9.Stable :
    {M : Type} → [inst : AddCommGroup M] → [inst_1 : _root_.Module ℂ M] → Set (Module.End ℂ M) → Submodule ℂ M → Prop :=
    fun {M : Type} [AddCommGroup M] [_root_.Module ℂ M] (Op : Set (Module.End ℂ M)) (P : Submodule ℂ M) ↦
      ∀ g ∈ Op, ∀ x ∈ P, (g : M → M) x ∈ P


