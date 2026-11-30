-- Prove2me | Definitions.hex_14.hex_aa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsSmooth
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsSmooth
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T11:41:42.375934+00:00
-- url     : https://prove2.me/theorems/14aaf51f-7b49-4429-b7ad-4d6bcc30b2cb
-- title:
--   Is Smooth
-- statement:
--   Definitions and structural lemmas for Is Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IsSmooth.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable def UpperTheory.Reformulated.B.DYka2.IsSmooth :
    {k G V : Type} →
      [inst : Field k] →
        [inst_1 : Group G] →
          [inst_2 : AddCommGroup V] → [inst_3 : _root_.Module k V] → [TopologicalSpace G] → Representation k G V → Prop :=
    fun {k G V : Type} [Field k] [Group G] [AddCommGroup V] [_root_.Module k V] [TopologicalSpace G]
        (ρ : Representation k G V) ↦
      ∀ (v : V), IsOpen {g : G | ((ρ : G → V →ₗ[k] V) g : V → V) v = v}


