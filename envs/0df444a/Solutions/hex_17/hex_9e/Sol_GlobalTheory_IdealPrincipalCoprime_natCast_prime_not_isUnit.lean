-- Prove2me | solution 1 for GlobalTheory.IdealPrincipalCoprime.natCast_prime_not_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:20:18.252595+00:00
-- url     : https://prove2.me/submissions/745a8e3c-7fae-4fa3-a3a1-abb2c8fc2f15

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoprimeIdealMulEqSpanNumberField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NumberField
open GlobalTheory GlobalTheory.IdealPrincipalCoprime
namespace GlobalTheory.IdealPrincipalCoprime
theorem _root_.solution (F : Type) [Field F] [NumberField F] {p : ℕ} (hp : p.Prime) :
    ¬ IsUnit (p : 𝓞 F) := by
  intro h
  have h1 := h.map (Algebra.norm ℤ (S := 𝓞 F))
  rw [← map_natCast (algebraMap ℤ (𝓞 F)), Algebra.norm_algebraMap,
    isUnit_pow_iff Module.finrank_pos.ne', Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at h1
  exact hp.ne_one h1
end GlobalTheory.IdealPrincipalCoprime
