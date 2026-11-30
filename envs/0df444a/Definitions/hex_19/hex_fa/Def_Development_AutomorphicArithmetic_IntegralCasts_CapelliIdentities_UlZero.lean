-- Prove2me | Definitions.hex_19.hex_fa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UlZero
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UlZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:55:04.247715+00:00
-- url     : https://prove2.me/theorems/19fa7b11-9541-4bf9-97be-7f24a1484151
-- title:
--   Ul Zero
-- statement:
--   Definitions and structural lemmas for Ul Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/UlZero.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable def UpperTheory.Reformulated.B.Rb1.Zc :
    {D N : Type} → [inst : Group D] → [TopologicalSpace D] → [inst_2 : AddCommGroup N] → Representation ℤ D N → Set (D → N) :=
    fun {D N : Type} [Group D] [TopologicalSpace D] [AddCommGroup N] (ρ : Representation ℤ D N) ↦
      {z : D → N | IsLocallyConstant z ∧ ∀ (s t : D), z (s * t) = z s + ((ρ : D → N →ₗ[ℤ] N) s : N → N) (z t)}


