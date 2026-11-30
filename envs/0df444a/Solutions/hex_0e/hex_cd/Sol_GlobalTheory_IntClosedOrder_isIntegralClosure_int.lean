-- Prove2me | solution 1 for GlobalTheory.IntClosedOrder.isIntegralClosure_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:08:30.78624+00:00
-- url     : https://prove2.me/submissions/1d023a03-f0bd-42d4-a100-42d0acc511cf

import Mathlib
import Definitions.hex_1c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrallyClosedFiniteDedekindClassFinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IntClosedOrder
namespace GlobalTheory.IntClosedOrder
theorem _root_.solution (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Module.Finite ℤ A] : IsIntegralClosure A ℤ (FractionRing A) := by
  haveI : Algebra.IsIntegral ℤ A := Algebra.IsIntegral.of_finite ℤ A
  refine ⟨IsFractionRing.injective A (FractionRing A), fun {x} => ⟨fun hx => ?_, ?_⟩⟩
  · exact (IsIntegrallyClosed.isIntegral_iff (R := A) (K := FractionRing A)).mp
      (IsIntegral.tower_top (A := A) hx)
  · rintro ⟨a, rfl⟩
    exact (Algebra.IsIntegral.isIntegral (R := ℤ) a).algebraMap
end GlobalTheory.IntClosedOrder
