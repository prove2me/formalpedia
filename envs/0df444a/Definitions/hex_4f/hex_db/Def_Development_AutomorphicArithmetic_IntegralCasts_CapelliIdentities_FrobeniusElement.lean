-- Prove2me | Definitions.hex_4f.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FrobeniusElement
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FrobeniusElement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T20:00:17.044524+00:00
-- url     : https://prove2.me/theorems/4fdb41d1-0dba-58b1-af57-6c0811bce9e9
-- title:
--   Frobenius Element
-- statement:
--   Definitions and structural lemmas for Frobenius Element, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FrobeniusElement.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable def UpperTheory.Reformulated.B.FrobeniusElement.frb :
    {l : ℕ} → [Fact (Nat.Prime l)] → {B₀ : Type} → [inst : CommRing B₀] → (↑l : B₀) = (0 : B₀) → B₀ →+* B₀ :=
  fun {l} [hl : Fact (Nat.Prime l)] {B₀} [CommRing B₀] h =>
    { toFun := fun x => x ^ l
      map_one' := one_pow l
      map_mul' := fun x y => mul_pow x y l
      map_zero' := zero_pow hl.out.ne_zero
      map_add' := fun x y => by
        obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hl.out x y
        rw [hr, h]
        ring }


