-- Prove2me | Definitions.hex_95.hex_f4.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_EmbDefY
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_EmbDefY
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T18:19:19.201755+00:00
-- url     : https://prove2.me/theorems/95f43746-ce6f-5af5-b26b-5a3960326758
-- title:
--   Emb Def Y
-- statement:
--   Definitions and structural lemmas for Emb Def Y, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/EmbDefY.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace KStar.Ram
open IsLocalRing NumberField
def embOver {B : Type*} [CommRing B] (R : Type*) [CommRing R] [IsLocalRing R] (P : Ideal B) :
    Set (B →+* R) :=
  {σ | (maximalIdeal R).comap σ = P}
def inertiaCoset {B R : Type*} [CommRing B] [CommRing R] [IsLocalRing R] (τ : B →+* R) :
    Set (B →+* R) :=
  {σ | ∀ x, σ x - τ x ∈ maximalIdeal R}
end KStar.Ram


