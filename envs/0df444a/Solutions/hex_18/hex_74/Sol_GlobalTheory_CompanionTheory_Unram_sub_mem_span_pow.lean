-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Unram.sub_mem_span_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:20:42.926527+00:00
-- url     : https://prove2.me/submissions/7da877a0-136a-475f-bc67-9faedff5f6bc

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_e3.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedDictionaryPartB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Unram
namespace GlobalTheory.CompanionTheory.Unram
theorem _root_.solution {O : Type*} [CommRing O] (τ : O →+* O) (π : O) (q : ℕ)
    (hτπ : τ π = π) (hq : (q : O) ∈ Ideal.span {π})
    (hpow : ∀ x : O, x ^ q - x ∈ Ideal.span {π})
    (h1 : ∀ x : O, τ x - x ∈ Ideal.span {π}) (m : ℕ) (hm : 1 ≤ m) :
    ∀ x : O, τ x - x ∈ (Ideal.span {π}) ^ m := by
  induction m, hm using Nat.le_induction with
  | base => simpa using h1
  | succ m hm ih =>
    intro x
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (hpow x)
    have e1 : τ (x ^ q - x) = τ z * π := by rw [← hz, map_mul, hτπ]
    rw [map_sub, map_pow] at e1
    have hsum : ∑ i ∈ Finset.range q, (τ x) ^ i * x ^ (q - 1 - i) ∈ Ideal.span {π} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
      have hab : Ideal.Quotient.mk (Ideal.span {π}) (τ x) = Ideal.Quotient.mk (Ideal.span {π}) x :=
        Ideal.Quotient.eq.mpr (h1 x)
      simp only [map_mul, map_pow, hab]
      rw [Finset.sum_congr rfl (fun i hi => by
        rw [← pow_add, show i + (q - 1 - i) = q - 1 by have := Finset.mem_range.mp hi; omega]),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [show ((q : ℕ) : O ⧸ Ideal.span {π}) = Ideal.Quotient.mk (Ideal.span {π}) (q : O) by simp,
        Ideal.Quotient.eq_zero_iff_mem.mpr hq, zero_mul]
    have hA : (τ x) ^ q - x ^ q ∈ (Ideal.span {π}) ^ (m + 1) := by
      rw [← geom_sum₂_mul, pow_succ']
      exact Ideal.mul_mem_mul hsum (ih x)
    have hB : (τ z - z) * π ∈ (Ideal.span {π}) ^ (m + 1) := by
      rw [pow_succ]
      exact Ideal.mul_mem_mul (ih z) (Ideal.mem_span_singleton_self π)
    have e2 : τ x - x = ((τ x) ^ q - x ^ q) - (τ z - z) * π := by
      linear_combination (-1 : O) * e1 - hz
    rw [e2]
    exact Ideal.sub_mem _ hA hB
end GlobalTheory.CompanionTheory.Unram
