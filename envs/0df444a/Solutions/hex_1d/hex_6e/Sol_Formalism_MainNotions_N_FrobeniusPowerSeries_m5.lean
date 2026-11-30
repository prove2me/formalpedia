-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.m5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:21:50.385905+00:00
-- url     : https://prove2.me/submissions/ff649dea-7536-425f-86f5-77d6701b3404

import Definitions.hex_06.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_QuotientDistinguishedTorsionFree
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Filtration
import Definitions.hex_ee.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_MemPairOfMemSingle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
omit hϖ
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution {R : Type*} [CommRing R] (x x' t : R) (a s : ℕ) (hs : 1 ≤ s)
    (h : x - x' ∈ Ideal.span {t}) : x ^ (a + s - 1) ∈ Ideal.span {x' ^ a, t ^ s} := by
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 h
  have hx : x = x' + t * y := by linear_combination (-1 : R) * hy
  rw [hx, add_pow]
  apply Ideal.sum_mem
  intro m hm
  rw [Finset.mem_range] at hm
  by_cases ham : a ≤ m
  · have e : x' ^ m = x' ^ a * x' ^ (m - a) := by rw [← pow_add, Nat.add_sub_cancel' ham]
    rw [e]
    apply Ideal.mul_mem_right
    apply Ideal.mul_mem_right
    apply Ideal.mul_mem_right
    exact Ideal.subset_span (by simp)
  · push_neg at ham
    have hs' : s ≤ a + s - 1 - m := by omega
    have e : (t * y) ^ (a + s - 1 - m) = t ^ s * (t ^ (a + s - 1 - m - s) * y ^ (a + s - 1 - m)) := by
      rw [mul_pow, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hs']
    rw [e]
    apply Ideal.mul_mem_right
    apply Ideal.mul_mem_left
    apply Ideal.mul_mem_right
    exact Ideal.subset_span (by simp)
end Formalism.MainNotions.N.FrobeniusPowerSeries
