-- Prove2me | solution 1 for PiNormality.ClearedRows.cleared_entry_expansion
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:16:34.704312+00:00
-- url     : https://prove2.me/submissions/b753d72d-75ef-424a-8018-05ded07fb6de

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Theorems.hex_d1.hex_8b.Thm_PiNormality_ClearedRows_entry_expansion
import Theorems.hex_f6.hex_2a.Thm_PiNormality_ClearedRows_fixed_labels
import Theorems.hex_a1.hex_74.Thm_PiNormality_ClearedRows_scale_entry
open scoped BigOperators
open OAI.PiExponent

namespace PiNormality.ClearedRows

open InterpolationMatrix

















theorem extract_base {m : ℕ} (b : ℕ) (n β : Fin m → ℕ) (a : Fin m →₀ ℕ) :
    (∏ i, ((a i).choose (β i) : ℂ)) *
        (∏ i, ((b : ℂ) ^ n i) ^ (a i - β i)) =
      (∏ i, ((a i).choose (β i) : ℂ)) * (b : ℂ) ^ (cost n a - cost n β) := by
  classical
  by_cases hb : ∀ i, β i ≤ a i
  · congr 1
    simp only [← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    have h : (∑ i, n i * (a i - β i)) + cost n β = cost n a := by
      unfold cost
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Nat.mul_add, Nat.sub_add_cancel (hb i)]
    omega
  · push Not at hb
    obtain ⟨i, hi⟩ := hb
    have hz : (∏ i, ((a i).choose (β i) : ℂ)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [Nat.choose_eq_zero_of_lt hi]
    simp [hz]



























open MatrixArithmetic



end PiNormality.ClearedRows
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent
open OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic
open PiNormality PiNormality.ClearedRows
open PiNormality.ClearedRows
open PiNormality.ClearedRows
theorem solution {m : ℕ} (b : ℕ) (hb : b ≠ 0) (n : Fin m → ℕ)
    (p : Fin m → ℤ) (T e β α : Fin m → ℕ) (j s h L : ℕ) (hh : h ≤ L)
    (S : Finset (Fin m →₀ ℕ))
    (hS : ∀ a : Fin m →₀ ℕ, (∀ i, a i ≤ α i) → a ∈ S) :
    (∏ i, (Nat.lcmUpto (T i - 1) : ℂ) ^ e i) *
      ((∏ i, ((b : ℂ) ^ n i) ^ α i) / (∏ i, ((b : ℂ) ^ n i) ^ β i)) *
      entry (fun i => 2 * Complex.I * (p i : ℂ) / ((b : ℂ) ^ n i))
        (fun i => truncatedLog (T i)) j s β h α =
    ∑ a ∈ S, ∑ l ∈ Finset.range (L + 1),
      ((b : ℂ) ^ (cost n a - cost n β) * clearedScalar T e β s a l) *
        vectorCoordinate p j a l h α := by
  classical
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have hq (i : Fin m) : (b : ℂ) ^ n i ≠ 0 := pow_ne_zero _ hbC
  rw [mul_assoc, scale_entry _ _ _ hq]
  have hcenter (i : Fin m) : (b : ℂ) ^ n i *
      (2 * Complex.I * (p i : ℂ) / (b : ℂ) ^ n i) =
      2 * Complex.I * (p i : ℂ) := by field_simp [hq i]
  simp_rw [hcenter]
  rw [entry_expansion _ _ _ _ _ _ _ _ S hS, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [fixed_labels s L (fun l k =>
    ((∏ i, ((a i).choose (β i) : ℂ)) * (∏ i, ((b : ℂ) ^ n i) ^ (a i - β i)) *
      (∏ i, truncatedLog (T i) ^ (a i - β i)).coeff k) *
        ((h.choose l : ℂ) * centerFactor (fun i => (j : ℂ) * (2 * Complex.I * (p i : ℂ))) a α))]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    unfold clearedScalar vectorCoordinate
    split
    · rw [extract_base]
      ring
    · simp
  · intro l k hl
    simp [Nat.choose_eq_zero_of_lt (show h < l by omega)]
