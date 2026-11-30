-- Prove2me | solution 1 for OeisA158110.a_1
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-27T07:04:20.113039+00:00
-- url     : https://prove2.me/submissions/91213ec4-8759-42b6-9a2b-db154aef13cb

import Mathlib
import Definitions.hex_00.hex_37.Def_OeisA158110_Series
set_option autoImplicit false
open PowerSeries
open Finset
open OeisA158110 (logSeries a)

/-!
Warm-up: $a(1)=2$. Only $d=1$ contributes at degree $1$, giving $[x^1]L=2$.
-/

private lemma const_logSeries : (constantCoeff (logSeries 2 3) : ℚ) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [logSeries, coeff_mk]

private lemma coeff_one_L : coeff 1 (logSeries 2 3) = 2 := by
  simp [logSeries, coeff_mk]

private lemma coeff_one_pow_of_ge_two (d : ℕ) (hd : 2 ≤ d) :
    coeff 1 ((logSeries 2 3) ^ d) = 0 := by
  set L := logSeries 2 3
  have hord : (1 : ℕ∞) ≤ order L :=
    (one_le_order_iff_constCoeff_eq_zero).2 const_logSeries
  have hpow : (d : ℕ∞) ≤ order (L ^ d) := by
    calc
      (d : ℕ∞) = d • (1 : ℕ∞) := by simp
      _ ≤ d • order L := nsmul_le_nsmul_right hord d
      _ ≤ order (L ^ d) := le_order_pow L d
  have h1d : (1 : ℕ∞) < (d : ℕ∞) :=
    (Nat.cast_lt (α := ℕ∞)).mpr (Nat.lt_of_lt_of_le (by decide : 1 < 2) hd)
  exact coeff_of_lt_order 1 (lt_of_lt_of_le h1d hpow)

theorem solution : a 1 = 2 := by
  unfold a
  set L := logSeries 2 3
  have hHas : HasSubst L := HasSubst.of_constantCoeff_zero' const_logSeries
  rw [coeff_subst' hHas (exp ℚ) 1]
  let s : Finset ℕ := {0, 1}
  have hsupp :
      (Function.support fun d : ℕ => coeff d (exp ℚ) • coeff 1 (L ^ d)) ⊆ ↑s := by
    intro d hd
    have hne : coeff d (exp ℚ) • coeff 1 (L ^ d) ≠ 0 := hd
    have hd_le : d ≤ 1 := by
      by_contra hgt
      have hd2 : 2 ≤ d := by omega
      have hz : coeff 1 (L ^ d) = 0 := coeff_one_pow_of_ge_two d hd2
      simp [hz] at hne
    simp [s]
    omega
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  change ∑ d ∈ ({0, 1} : Finset ℕ), coeff d (exp ℚ) • coeff 1 (L ^ d) = 2
  rw [sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), sum_singleton]
  have t0 : coeff 0 (exp ℚ) • coeff 1 (L ^ 0) = 0 := by
    simp [pow_zero, PowerSeries.coeff_one]
  have t1 : coeff 1 (exp ℚ) • coeff 1 (L ^ 1) = 2 := by
    simp [coeff_exp, pow_one, Algebra.algebraMap_self, smul_eq_mul]
    simpa [L] using coeff_one_L
  rw [t0, t1, zero_add]
