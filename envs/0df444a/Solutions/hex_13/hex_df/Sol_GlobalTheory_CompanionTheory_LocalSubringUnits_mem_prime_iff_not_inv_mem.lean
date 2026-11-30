-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocalSubringUnits.mem_prime_iff_not_inv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:44:08.845485+00:00
-- url     : https://prove2.me/submissions/52861309-8bcb-4cd9-a2b9-9bbd167f134d

import Mathlib
import Definitions.hex_81.hex_38.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeMemIffNotUnitLocalization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalSubringUnits
namespace GlobalTheory.CompanionTheory.LocalSubringUnits
theorem _root_.solution :
    ∀ {K : Type} [Field K] (T : Subring K) (P : Ideal T) (_ : P.IsPrime) (t : T),
      t ∈ P ↔ ¬ ((t : K) ≠ 0 ∧ (t : K)⁻¹ ∈ (LocalSubring.ofPrime T P).toSubring) := by
  intro K _ T P hP t
  have key : IsUnit (algebraMap T (LocalSubring.ofPrime T P).toSubring t) ↔ t ∉ P :=
    IsLocalization.AtPrime.isUnit_to_map_iff (LocalSubring.ofPrime T P).toSubring P t
  have hcoe : ((algebraMap T (LocalSubring.ofPrime T P).toSubring t :
      (LocalSubring.ofPrime T P).toSubring) : K) = (t : K) := rfl
  constructor
  · rintro ht ⟨h0, hinv⟩
    refine key.1 (IsUnit.of_mul_eq_one ⟨(t : K)⁻¹, hinv⟩ ?_) ht
    apply Subtype.ext
    rw [Subring.coe_mul, hcoe]
    exact mul_inv_cancel₀ h0
  · intro h
    by_contra ht
    obtain ⟨u, hu⟩ := (key.2 ht).exists_right_inv
    have hu' : (t : K) * (u : K) = 1 := by
      have := congrArg (fun x : (LocalSubring.ofPrime T P).toSubring => (x : K)) hu
      simpa only [Subring.coe_mul, hcoe, Subring.coe_one] using this
    have h0 : (t : K) ≠ 0 := left_ne_zero_of_mul_eq_one hu'
    refine h ⟨h0, ?_⟩
    rw [inv_eq_of_mul_eq_one_right hu']
    exact u.2
end GlobalTheory.CompanionTheory.LocalSubringUnits
