-- Prove2me | solution 1 for GlobalTheory.AugmentationNilpotent.isNilpotent_of_trace_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:24:59.212869+00:00
-- url     : https://prove2.me/submissions/d58adee5-74e7-4661-a753-c0a632b44a17

import Mathlib
import Definitions.hex_45.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceMulEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory GlobalTheory.AugmentationNilpotent
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
namespace GlobalTheory.AugmentationNilpotent
theorem _root_.solution [CharZero K] [FiniteDimensional K V] (x : Module.End K V)
    (h : ∀ n : ℕ, LinearMap.trace K V (x ^ (n + 1)) = 0) : IsNilpotent x := by
  have hp : ∀ a : K[X], LinearMap.trace K V (aeval x (a * X)) = 0 := by
    intro a
    induction a using Polynomial.induction_on' with
    | add p q hp hq => rw [add_mul, map_add, map_add, hp, hq, add_zero]
    | monomial n c =>
      rw [monomial_mul_X, aeval_monomial, ← Algebra.smul_def, map_smul, h, smul_zero]
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd x.charpoly
    x.charpoly_monic.ne_zero 0
  set k := rootMultiplicity 0 x.charpoly
  rw [C_0, sub_zero] at hq hnd
  have hc : IsCoprime ((X : K[X]) ^ (k + 1)) q :=
    ((irreducible_X.coprime_iff_not_dvd).2 hnd).pow_left
  obtain ⟨a, b, hab⟩ := hc
  have h0 : aeval x (X ^ k * q) = 0 := by rw [← hq]; exact x.aeval_self_charpoly
  have hidem : IsIdempotentElem (aeval x (a * X ^ (k + 1))) := by
    unfold IsIdempotentElem
    rw [← map_mul]
    have : a * X ^ (k + 1) * (a * X ^ (k + 1)) = a * X ^ (k + 1) - (a * b * X) * (X ^ k * q) := by
      linear_combination (a * X ^ (k + 1)) * hab
    rw [this, map_sub, map_mul _ (a * b * X), h0, mul_zero, sub_zero]
  have he : aeval x (a * X ^ (k + 1)) = 0 := by
    apply (LinearMap.IsIdempotentElem.trace_eq_zero_iff hidem).1
    rw [pow_succ, ← mul_assoc]
    exact hp _
  refine ⟨k, ?_⟩
  have : (X : K[X]) ^ k = X ^ k * (a * X ^ (k + 1)) + b * (X ^ k * q) := by
    linear_combination (-X ^ k) * hab
  have h2 := congrArg (aeval x) this
  rw [map_add, map_mul _ (X ^ k), he, map_mul _ b, h0, map_pow, aeval_X] at h2
  simpa using h2
end GlobalTheory.AugmentationNilpotent
