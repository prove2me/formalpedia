-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.c3a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:34:16.733306+00:00
-- url     : https://prove2.me/submissions/ba61340f-269a-416d-8a88-1c3ddca25be0

import Definitions.hex_39.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_P2PowMemSpanCUniformizerPowP1PowMulXPow
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Theorems.hex_a7.hex_d1.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_l_eq_unit_mul_pow
import Theorems.hex_66.hex_e7.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_first_partial_unit_eq_exp
import Theorems.hex_a9.hex_e2.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_p_two_eq_l_mul_phi_eps_add_phi_u_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
private theorem le_eO_mul_of_l_ne_zero (hl0 : (l : O) ≠ 0) {k N : ℕ} (h : k ≤ eO (O := O) l * N) :
    (C ϖ : O⟦X⟧) ^ k ∣ (C (l : O)) ^ N := by
  obtain ⟨v, hv⟩ := l_eq_unit_mul_pow hϖ hl0
  have h1 : (C (l : O) : O⟦X⟧) ^ N = C ((v : O) ^ N) * C ϖ ^ (eO (O := O) l * N) := by
    rw [hv, pow_mul, map_mul, map_pow, map_pow, mul_pow, ← map_pow]
  rw [h1]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ h) _
private theorem le_mul_of_le_ceil_mul_of_le (x : ℝ) (k N e : ℕ) (hk : k ≤ ⌈(e : ℝ) * x⌉₊) (hx : x ≤ N) :
    k ≤ e * N := by
  have h : (e : ℝ) * x ≤ ((e * N : ℕ) : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
  exact hk.trans (Nat.ceil_le.2 h)
private theorem le_of_le_ceil_eO_mul (w B η k : ℕ)
    (hk : k ≤ ⌈(eO (O := O) l : ℝ) * ((w : ℝ) - B / l - η / (l : ℝ) ^ 2)⌉₊) :
    P.p 2 ^ w ∈ Ideal.span {C ϖ ^ k, P.p 1 ^ B * (X : O⟦X⟧) ^ η} := by
  set I := Ideal.span {C ϖ ^ k, P.p 1 ^ B * (X : O⟦X⟧) ^ η} with hI
  have hϖI : (C ϖ : O⟦X⟧) ^ k ∈ I := Ideal.subset_span (by simp)
  have hgI : P.p 1 ^ B * (X : O⟦X⟧) ^ η ∈ I := Ideal.subset_span (by simp)
  have hlpos : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  set a : ℝ := (B : ℝ) / l with ha
  set b : ℝ := (η : ℝ) / (l : ℝ) ^ 2 with hb
  have hBa : (B : ℝ) = a * l := by rw [ha]; field_simp
  have hηb : (η : ℝ) = b * l ^ 2 := by rw [hb]; field_simp
  have hb0 : 0 ≤ b := by positivity
  have hkey : ∀ N : ℕ, (w : ℝ) - a - b ≤ N → C ϖ ^ k ∣ (C (l : O) : O⟦X⟧) ^ N :=
    fun N hN => le_eO_mul_of_l_ne_zero hϖ P.hl0 (le_mul_of_le_ceil_mul_of_le hϖ _ _ _ _ hk hN)
  rw [P.p_two_eq_l_mul_phi_eps_add_phi_u_mul, add_comm, add_pow]
  refine Ideal.sum_mem _ fun j hj => ?_
  have hjw : j ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hc : (j : ℝ) ≤ a + b
  · obtain ⟨q, hq⟩ := hkey (w - j) (by push_cast [hjw]; linarith)
    have e1 : (P.φ P.u * P.p 1 ^ l) ^ j * (C (l : O) * P.φ P.eps) ^ (w - j) *
        ((w.choose j : ℕ) : O⟦X⟧) =
        C ϖ ^ k * (q * ((P.φ P.u * P.p 1 ^ l) ^ j * P.φ P.eps ^ (w - j) *
          ((w.choose j : ℕ) : O⟦X⟧))) := by
      rw [mul_pow (C (l : O)), hq]
      ring
    rw [e1]
    exact I.mul_mem_right _ hϖI
  · push_neg at hc
    have hBj : B ≤ l * j := by
      have h2 : (B : ℝ) < l * j := by
        rw [hBa]
        nlinarith
      exact_mod_cast h2.le
    set N := l * j - B with hN
    have hsplit : P.p 1 ^ (l * j) = P.p 1 ^ B * P.p 1 ^ N := by
      rw [← pow_add, hN, Nat.add_sub_cancel' hBj]
    have hexp : P.p 1 ^ N = ∑ m ∈ Finset.range (N + 1),
        (P.u * X ^ l) ^ m * (C (l : O) * P.eps) ^ (N - m) * ((N.choose m : ℕ) : O⟦X⟧) := by
      rw [P.first_partial_unit_eq_exp, add_comm, add_pow]
    have e2 : (P.φ P.u * P.p 1 ^ l) ^ j * (C (l : O) * P.φ P.eps) ^ (w - j) *
        ((w.choose j : ℕ) : O⟦X⟧) = ∑ m ∈ Finset.range (N + 1),
          P.p 1 ^ B * X ^ (l * m) * (P.φ P.u ^ j * P.u ^ m * (C (l : O) * P.eps) ^ (N - m) *
            ((N.choose m : ℕ) : O⟦X⟧) * (C (l : O) * P.φ P.eps) ^ (w - j) *
            ((w.choose j : ℕ) : O⟦X⟧)) := by
      rw [mul_pow, ← pow_mul, hsplit, hexp, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_pow P.u, ← pow_mul]
      ring
    rw [e2]
    refine Ideal.sum_mem _ fun m hm => ?_
    have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    by_cases hη : η ≤ l * m
    · have e3 : P.p 1 ^ B * (X : O⟦X⟧) ^ (l * m) = (P.p 1 ^ B * X ^ η) * X ^ (l * m - η) := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hη]
      rw [e3, mul_assoc]
      exact I.mul_mem_right _ hgI
    · push_neg at hη
      have hmr : (l : ℝ) * m < η := by exact_mod_cast hη
      have hcast : ((N - m : ℕ) : ℝ) = (l : ℝ) * j - B - m := by
        rw [Nat.cast_sub hmN, hN, Nat.cast_sub hBj]
        push_cast
        ring
      obtain ⟨q, hq⟩ := hkey (N - m + (w - j)) (by
        rw [Nat.cast_add, hcast, Nat.cast_sub hjw, hBa]
        rw [hηb] at hmr
        have hm' : (m : ℝ) ≤ b * l := by nlinarith
        have h3 : ((l : ℝ) - 1) * b ≤ ((l : ℝ) - 1) * (j - a) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        nlinarith)
      have e4 : P.p 1 ^ B * X ^ (l * m) * (P.φ P.u ^ j * P.u ^ m * (C (l : O) * P.eps) ^ (N - m) *
          ((N.choose m : ℕ) : O⟦X⟧) * (C (l : O) * P.φ P.eps) ^ (w - j) *
          ((w.choose j : ℕ) : O⟦X⟧)) =
          C ϖ ^ k * (q * (P.p 1 ^ B * X ^ (l * m) * P.φ P.u ^ j * P.u ^ m * P.eps ^ (N - m) *
            ((N.choose m : ℕ) : O⟦X⟧) * P.φ P.eps ^ (w - j) * ((w.choose j : ℕ) : O⟦X⟧))) := by
        rw [← mul_assoc (C ϖ ^ k) q, ← hq, pow_add]
        ring
      rw [e4]
      exact I.mul_mem_right _ hϖI
end Formalism.MainNotions.N.FrobeniusPowerSeries
end

set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace PhiData
theorem _root_.solution (y B : ℕ) (hB : 1 ≤ B) (k : ℕ)
    (hk : k ≤ ⌈(eO (O := O) l : ℝ) * ((y : ℝ) - B / (l : ℝ) ^ 2)⌉₊) :
    P.p 2 ^ y ∈ Ideal.span {C ϖ ^ k, (X : O⟦X⟧) ^ B} := by
  have h := le_of_le_ceil_eO_mul P hϖ y 0 B k (by simpa using hk)
  simpa using h
end PhiData
end Formalism.MainNotions.N.FrobeniusPowerSeries
