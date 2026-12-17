-- Prove2me | solution 1 for Young.Hybrid.LFunction_growth
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:59:40.083662+00:00
-- url     : https://prove2.me/submissions/e0591972-6561-4bf8-9341-46524bb2c099

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_9e.hex_17.Thm_Young_Hybrid_periodic_growth_prime
import Theorems.hex_16.hex_90.Thm_Young_Hybrid_window_sum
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











theorem periodic_growth {N : ℕ} (hN : 0 < N) (hf : ∀ n, f (n + N) = f n)
    (h0 : ∑ k ∈ range N, f (k + 1) = 0) {L : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L {s | -1 < s.re}) (hLS : ∀ s : ℂ, 1 < s.re → L s = LSeries f s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → ‖L s‖ ≤ C * (1 + ‖s‖) ^ 2 := by
  obtain ⟨C, hC, h⟩ := periodic_growth_prime hN hf h0 (isOpen_lt continuous_const Complex.continuous_re)
    (convex_halfSpace_re_gt (-1)).isPreconnected subset_rfl (z₀ := 2) (by simp; norm_num)
    (by norm_num) hL hLS
  exact ⟨C, hC, fun s hs ↦ h s (by simp; linarith) hs⟩

/-! ### Dirichlet `L`-functions -/

theorem sum_range_zmod {N : ℕ} [NeZero N] (g : ZMod N → ℂ) :
    ∑ k ∈ range N, g (k : ZMod N) = ∑ a : ZMod N, g a := by
  refine Finset.sum_bij (fun k _ ↦ (k : ZMod N)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro a ha b hb hab
    have := congrArg ZMod.val hab
    rwa [ZMod.val_cast_of_lt (mem_range.mp ha), ZMod.val_cast_of_lt (mem_range.mp hb)] at this
  · intro a _
    exact ⟨a.val, mem_range.mpr (ZMod.val_lt a), ZMod.natCast_zmod_val a⟩
  · intro _ _; rfl



/-! ### The Riemann zeta function, through `η(s) = (1 - 2^{1-s}) ζ(s)` -/















end Young.Hybrid



open Finset Complex
open Young
open Young.Hybrid
variable {f : ℕ → ℂ}

/-- **Polynomial growth of `L(s, χ)`** for `χ ≠ 1`: `|L(s, χ)| ≤ C (1 + |s|)²` on `Re s ≥ -1/2`. -/
theorem solution {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → ‖DirichletCharacter.LFunction χ s‖ ≤ C * (1 + ‖s‖) ^ 2 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hf : ∀ n : ℕ, χ ((n + N : ℕ) : ZMod N) = χ (n : ZMod N) := fun n ↦ by simp
  have h0 : ∑ k ∈ range N, χ ((k + 1 : ℕ) : ZMod N) = 0 := by
    have hw := window_sum (g := fun k : ℕ ↦ χ (k : ZMod N)) hf 1
    simp only [add_comm 1] at hw
    rw [hw, sum_range_zmod (fun a ↦ χ a), MulChar.sum_eq_zero_of_ne_one hχ]
  refine periodic_growth (f := fun n : ℕ ↦ χ (n : ZMod N)) hN hf h0
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn fun s hs ↦ ?_
  exact DirichletCharacter.LFunction_eq_LSeries χ hs
