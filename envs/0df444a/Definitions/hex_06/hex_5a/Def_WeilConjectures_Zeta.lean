-- Prove2me | Definitions.hex_06.hex_5a.Def_WeilConjectures_Zeta
-- name    : WeilConjectures_Zeta
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:04:44.797751+00:00
-- url     : https://prove2.me/theorems/065aa347-a4a0-59ea-af2a-98829addcb52
-- title:
--   The zeta series of a sequence of point counts
-- statement:
--   For $N:\mathbb N\to\mathbb N$, `countingSeries N` is $\sum_{m\ge0}N(m+1)X^m\in\mathbb Q[[X]]$ (additive in $N$), and `IsZetaSeries N Z` says that $Z$ has constant term $1$ and logarithmic derivative `countingSeries N`, i.e. $Z=\exp(\sum_{m\ge1}N(m)T^m/m)$: this characterizes the platform's `zetaOfCounts N`.
-- source:
--   Standard (Weil, Numbers of solutions of equations in finite fields, 1949); formulation of this project. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.RingTheory.PowerSeries.Derivative
import Definitions.hex_4f.hex_d3.Def_FiniteFields_Dwork_Foundations
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The zeta series of a sequence of point counts -/

noncomputable section

open PowerSeries

namespace WeilConjectures

def countingSeries (N : ℕ → ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun m ↦ (N (m + 1) : ℚ)

@[simp]
theorem coeff_countingSeries (N : ℕ → ℕ) (m : ℕ) :
    coeff m (countingSeries N) = (N (m + 1) : ℚ) := by
  simp [countingSeries]

theorem countingSeries_add (N₁ N₂ : ℕ → ℕ) :
    countingSeries (N₁ + N₂) = countingSeries N₁ + countingSeries N₂ := by
  ext m
  simp

def IsZetaSeries (N : ℕ → ℕ) (Z : ℚ⟦X⟧) : Prop :=
  constantCoeff Z = 1 ∧ d⁄dX ℚ Z = countingSeries N * Z

theorem IsZetaSeries.unique {N : ℕ → ℕ} {Z W : ℚ⟦X⟧}
    (hZ : IsZetaSeries N Z) (hW : IsZetaSeries N W) : Z = W :=
  PowerSeries.eq_of_derivative_eq_mul
    (by rw [hZ.2, mul_comm]) (by rw [hW.2, mul_comm]) (hZ.1.trans hW.1.symm)

def zetaLog (N : ℕ → ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun m ↦ if m = 0 then (0 : ℚ) else (N m : ℚ) / (m : ℚ)

theorem zetaOfCounts_eq (N : ℕ → ℕ) :
    zetaOfCounts N = (PowerSeries.exp ℚ).subst (zetaLog N) := rfl

@[simp]
theorem constantCoeff_zetaLog (N : ℕ → ℕ) : constantCoeff (zetaLog N) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, zetaLog, coeff_mk]
  simp

theorem hasSubst_zetaLog (N : ℕ → ℕ) : HasSubst (zetaLog N) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_zetaLog N)

theorem derivative_zetaLog (N : ℕ → ℕ) : d⁄dX ℚ (zetaLog N) = countingSeries N := by
  ext m
  rw [coeff_derivative, zetaLog, coeff_mk, coeff_countingSeries]
  have hne : (m : ℚ) + 1 ≠ 0 := by positivity
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
  push_cast
  field_simp

theorem constantCoeff_zetaOfCounts (N : ℕ → ℕ) : constantCoeff (zetaOfCounts N) = 1 := by
  rw [zetaOfCounts_eq, ← coeff_zero_eq_constantCoeff_apply,
    coeff_subst' (hasSubst_zetaLog N), finsum_eq_single _ 0]
  · simp
  · intro e he
    simp [he, constantCoeff_zetaLog]

theorem derivative_zetaOfCounts (N : ℕ → ℕ) :
    d⁄dX ℚ (zetaOfCounts N) = countingSeries N * zetaOfCounts N := by
  rw [zetaOfCounts_eq, derivative_subst (hasSubst_zetaLog N), derivative_exp,
    derivative_zetaLog, mul_comm]

theorem zetaOfCounts_isZetaSeries (N : ℕ → ℕ) : IsZetaSeries N (zetaOfCounts N) :=
  ⟨constantCoeff_zetaOfCounts N, derivative_zetaOfCounts N⟩

theorem IsZetaSeries.eq_zetaOfCounts {N : ℕ → ℕ} {Z : ℚ⟦X⟧} (hZ : IsZetaSeries N Z) :
    Z = zetaOfCounts N :=
  hZ.unique (zetaOfCounts_isZetaSeries N)

theorem zetaOfCounts_congr {N N' : ℕ → ℕ} (h : ∀ m, 1 ≤ m → N m = N' m) :
    zetaOfCounts N = zetaOfCounts N' := by
  have hc : countingSeries N = countingSeries N' := by
    ext m
    simp [h (m + 1) (Nat.succ_pos m)]
  refine (zetaOfCounts_isZetaSeries N).unique ⟨constantCoeff_zetaOfCounts N', ?_⟩
  rw [hc]
  exact derivative_zetaOfCounts N'

theorem zetaOfCounts_add (N₁ N₂ : ℕ → ℕ) :
    zetaOfCounts (N₁ + N₂) = zetaOfCounts N₁ * zetaOfCounts N₂ := by
  refine (zetaOfCounts_isZetaSeries _).unique ⟨?_, ?_⟩
  · rw [map_mul, constantCoeff_zetaOfCounts, constantCoeff_zetaOfCounts, one_mul]
  · rw [(derivative ℚ).leibniz, smul_eq_mul, smul_eq_mul,
      derivative_zetaOfCounts, derivative_zetaOfCounts, countingSeries_add]
    ring

theorem zetaOfCounts_zero : zetaOfCounts 0 = 1 := by
  refine ((zetaOfCounts_isZetaSeries 0).unique ⟨map_one _, ?_⟩)
  have h0 : countingSeries 0 = 0 := by
    ext m
    simp
  rw [h0, zero_mul]
  exact Derivation.map_one_eq_zero _

theorem zetaOfCounts_sum {ι : Type*} (s : Finset ι) (N : ι → ℕ → ℕ) :
    zetaOfCounts (∑ i ∈ s, N i) = ∏ i ∈ s, zetaOfCounts (N i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zetaOfCounts_zero
  | insert i s hi ih => rw [Finset.sum_insert hi, zetaOfCounts_add, Finset.prod_insert hi, ih]

def geometricSeries (a : ℚ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun m ↦ a ^ m

theorem geometricSeries_isZetaSeries (a : ℕ) :
    IsZetaSeries (fun m ↦ a ^ m) (geometricSeries (a : ℚ)) := by
  constructor
  · rw [← coeff_zero_eq_constantCoeff_apply]
    simp [geometricSeries]
  · ext n
    rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [geometricSeries, coeff_mk, coeff_countingSeries, Nat.cast_pow]
    calc
      (a : ℚ) ^ (n + 1) * (n + 1) = ∑ _k ∈ Finset.range n.succ, (a : ℚ) ^ (n + 1) := by
        simp [nsmul_eq_mul, mul_comm]
      _ = ∑ k ∈ Finset.range n.succ, (a : ℚ) ^ (k + 1) * (a : ℚ) ^ (n - k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← pow_add]
        have hk' : k < n.succ := Finset.mem_range.mp hk
        congr 1
        omega

theorem geometricSeries_mul_one_sub (a : ℚ) :
    geometricSeries a * (1 - C a * X) = 1 := by
  have h : geometricSeries a = rescale a (PowerSeries.mk 1 : ℚ⟦X⟧) := by
    ext n
    simp [geometricSeries]
  rw [h, ← rescale_X]
  have hsub : (1 : ℚ⟦X⟧) - rescale a X = rescale a (1 - X) := by
    rw [map_sub, map_one]
  rw [hsub, ← map_mul, mk_one_mul_one_sub_eq_one, map_one]

theorem zetaOfCounts_pow_mul (a : ℕ) :
    zetaOfCounts (fun m ↦ a ^ m) * (1 - C (a : ℚ) * X) = 1 := by
  rw [← (geometricSeries_isZetaSeries a).eq_zetaOfCounts, geometricSeries_mul_one_sub]

end WeilConjectures


