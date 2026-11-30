-- Prove2me | Definitions.hex_ce.hex_65.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FrobeniusElementAlt
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FrobeniusElementAlt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T20:00:20.061257+00:00
-- url     : https://prove2.me/theorems/ce655a7e-f869-5e8b-8c72-68ac3ce6058c
-- title:
--   Frobenius Element Alt
-- statement:
--   Definitions and structural lemmas for Frobenius Element Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FrobeniusElementAlt.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable def UpperTheory.Reformulated.B.FrobeniusElementAlt.frb :
    {l : ℕ} → [Fact (Nat.Prime l)] → {B : Type} → [inst : CommRing B] → (↑l : B) = (0 : B) → B →+* B :=
  fun {l} hl {B} _ h =>
    { toFun := fun x => x ^ l
      map_one' := one_pow l
      map_mul' := fun x y => mul_pow x y l
      map_zero' := zero_pow hl.out.ne_zero
      map_add' := fun x y => by
        rw [add_pow_prime_eq hl.out x y, h]
        simp }


