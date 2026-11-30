-- Prove2me | solution 1 for GlobalTheory.SteinFibre.exists_mul_eq_mul_pow_of_uniformizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:54:15.430071+00:00
-- url     : https://prove2.me/submissions/f46fece3-e867-4923-b7c9-1d39248e5ebd

import Mathlib
import Definitions.hex_52.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdEqZeroOfUnderEqBot
import Definitions.hex_55.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformizerOrderMultiplicative

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option autoImplicit false
open GlobalTheory GlobalTheory.SteinFibre
namespace GlobalTheory.SteinFibre
theorem _root_.solution {A : Type} [CommRing A] [IsDedekindDomain A]
    (P : Ideal A) [P.IsPrime] (π a : A) (n : ℕ) (hπ : π ∈ P) (hπ2 : π ∉ P ^ 2)
    (ha : a ∈ P ^ n) (ha1 : a ∉ P ^ (n + 1)) :
    ∃ s s' : A, s ∉ P ∧ s' ∉ P ∧ s' * a = s * π ^ n := by
  have h1 : P ∣ Ideal.span {π} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hπ)
  obtain ⟨J, hJ⟩ := h1
  have hJP : ¬ J ≤ P := fun h => hπ2 (by
    have : Ideal.span {π} ≤ P ^ 2 := by rw [hJ, sq]; exact Ideal.mul_mono_right h
    exact this (Ideal.mem_span_singleton_self π))
  have hJn : ¬ J ^ n ≤ P := fun h => hJP (Ideal.IsPrime.le_of_pow_le h)
  obtain ⟨s', hs'J, hs'P⟩ := SetLike.not_le_iff_exists.1 hJn
  have hmem : s' * a ∈ Ideal.span {π ^ n} := by
    rw [← Ideal.span_singleton_pow, hJ, mul_pow, mul_comm]
    exact Ideal.mul_mem_mul hs'J ha
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 hmem
  refine ⟨s, s', ?_, hs'P, hs.symm⟩
  intro hsP
  have h2 : s' * a ∈ P ^ (n + 1) := by
    rw [← hs, pow_succ']
    exact Ideal.mul_mem_mul hsP (Ideal.pow_mem_pow hπ n)
  rcases Ideal.IsPrime.mul_mem_pow P h2 with h | h
  · exact hs'P h
  · exact ha1 h
end GlobalTheory.SteinFibre
