-- Prove2me | solution 1 for Young.Hybrid.LSeries_etaF
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:41:46.959483+00:00
-- url     : https://prove2.me/submissions/86d282ee-5da0-43f6-a3b3-b2d04964e4bd

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# Polynomial growth of Dirichlet series with periodic coefficients (Theorem 1.5, stage B)

Let `f : ℕ → ℂ` be `N`-periodic with `Σ_{k=1}^N f(k) = 0`. Write `S(n) = Σ_{k ≤ n} f(k)`,
`c₀ = (1/N) Σ_{j=1}^N S(j)` and `T(n) = Σ_{j ≤ n} (S(j) - c₀)`. Both `S` and `T` are periodic,
hence bounded. Summing by parts twice,
`Σ f(n) n^{-s} = c₀ + Σ_n T(n) (n^{-s} - 2(n+1)^{-s} + (n+2)^{-s})` for `Re s > 1`
(`LSeries_eq_c0_add`), and the right side is holomorphic on `Re s > -1`, where the second difference
is `≪ |s||s+1| n^{-Re s - 2}`. Hence the continuation is `≪ 1 + |s||s+1|` on `Re s ≥ -1/2`.
-/

open Finset Complex

namespace Young.Hybrid

section Periodic

variable {N : ℕ} (f : ℕ → ℂ)









variable {f}









end Periodic

/-! ### The second summation by parts -/









variable {f : ℕ → ℂ}













/-! ### The second difference is small -/







/-! ### The continuation and its growth -/













/-! ### Dirichlet `L`-functions -/





/-! ### The Riemann zeta function, through `η(s) = (1 - 2^{1-s}) ζ(s)` -/















end Young.Hybrid



open Finset Complex
open Young
open Young.Hybrid
variable {f : ℕ → ℂ}

theorem solution {s : ℂ} (hs : 1 < s.re) :
    LSeries etaF s = (1 - 2 ^ (1 - s)) * riemannZeta s := by
  have h1 : Summable (LSeries.term (fun _ ↦ (1 : ℂ)) s) :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ by simp) hs
  have hE := h1.comp_injective (mul_right_injective₀ (two_ne_zero : (2 : ℕ) ≠ 0))
  have hO := h1.comp_injective (fun a b h ↦ by simpa using h :
    Function.Injective fun k : ℕ ↦ 2 * k + 1)
  have he : Summable (LSeries.term etaF s) :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ by simp [etaF]) hs
  have heE := he.comp_injective (mul_right_injective₀ (two_ne_zero : (2 : ℕ) ≠ 0))
  have heO := he.comp_injective (fun a b h ↦ by simpa using h :
    Function.Injective fun k : ℕ ↦ 2 * k + 1)
  set E := ∑' k, LSeries.term (fun _ ↦ (1 : ℂ)) s (2 * k)
  set O := ∑' k, LSeries.term (fun _ ↦ (1 : ℂ)) s (2 * k + 1)
  have hz : riemannZeta s = E + O := by
    rw [← LSeries_one_eq_riemannZeta hs, LSeries]
    exact (tsum_even_add_odd hE hO).symm
  have hEz : E = 2 ^ (-s) * riemannZeta s := by
    rw [← LSeries_one_eq_riemannZeta hs, LSeries, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [LSeries.term_of_ne_zero (by omega), LSeries.term_of_ne_zero hk.ne']
      rw [Nat.cast_mul, natCast_mul_natCast_cpow 2 k s, cpow_neg]
      have h2 : ((2 : ℕ) : ℂ) ^ s ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; norm_num
      have hk' : (k : ℂ) ^ s ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; exact fun h ↦ hk.ne' (by exact_mod_cast h.1)
      simp only [Pi.one_apply]
      push_cast at h2 ⊢
      field_simp
  have hη : LSeries etaF s = -E + O := by
    rw [LSeries, ← tsum_even_add_odd heE heO, ← tsum_neg]
    refine congrArg₂ (· + ·) (tsum_congr fun k ↦ ?_) (tsum_congr fun k ↦ ?_)
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · rw [LSeries.term_of_ne_zero (by omega), LSeries.term_of_ne_zero (by omega)]
        simp [etaF, pow_succ, pow_mul]
        ring
    · rw [LSeries.term_of_ne_zero (by omega), LSeries.term_of_ne_zero (by omega)]
      simp [etaF, pow_succ, pow_mul]
  have h2 : (2 : ℂ) ^ (1 - s) = 2 * 2 ^ (-s) := by
    rw [sub_eq_add_neg, cpow_add _ _ two_ne_zero, cpow_one]
  rw [hη, h2]
  linear_combination -hz - 2 * hEz
