-- Prove2me | solution 1 for GlobalTheory.UnitSpan.injective_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:29:30.209354+00:00
-- url     : https://prove2.me/submissions/32b46352-a839-4485-98c5-5e1986e96110

import Mathlib
import Definitions.hex_bf.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLogSpanTraceZeroStatement
import Definitions.hex_c7.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitPowerInOrderStatement
import Definitions.hex_16.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLogarithmSpanning

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.UnitSpan
namespace GlobalTheory.UnitSpan
theorem _root_.solution (K : Type) [CommRing K] [IsDomain K] [Module.Finite ℤ K]
    (τ : K →+* ℂ) : Function.Injective τ := by
  haveI : Algebra.IsIntegral ℤ K := Algebra.IsIntegral.of_finite ℤ K
  rw [injective_iff_map_eq_zero]
  have hk : RingHom.ker τ = ⊥ := by
    apply Ideal.eq_bot_of_comap_eq_bot (R := ℤ)
    rw [RingHom.comap_ker]
    have : τ.comp (algebraMap ℤ K) = Int.castRingHom ℂ := RingHom.ext_int _ _
    rw [this]
    exact (RingHom.injective_iff_ker_eq_bot _).mp Int.cast_injective
  intro a ha
  have : a ∈ RingHom.ker τ := ha
  rw [hk] at this
  exact this
end GlobalTheory.UnitSpan
