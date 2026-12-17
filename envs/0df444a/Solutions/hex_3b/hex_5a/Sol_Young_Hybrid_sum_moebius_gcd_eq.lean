-- Prove2me | solution 1 for Young.Hybrid.sum_moebius_gcd_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:46:59.501491+00:00
-- url     : https://prove2.me/submissions/1564f5d4-95d7-4c99-8ab5-e750445fb287

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Theorems.hex_2e.hex_8b.Thm_Young_Hybrid_sum_moebius_divisors_eq
import Mathlib

/-!
# Fixing the gcds by Möbius inversion (blueprint, Prop. 5.5, Step 2)

For pairs `x = (a₁, b₁)`, `y = (a₂, b₂)`, the cross terms are `m₁ = a₁b₂/(g₁g₂)`,
`m₂ = a₂b₁/(g₁g₂)` with `g₁ = (a₁, a₂)`, `g₂ = (b₁, b₂)` (`gcd_mul_cross`). The gcds couple
`x` and `y`. Instead of the paper's parametrisation by smooth parts, fix them by Möbius:
`1[(a₁, a₂) = g₁] = Σ_e μ(e) 1[g₁e ∣ a₁] 1[g₁e ∣ a₂]`, which is separable.

* `sum_moebius_gcd_eq`: `Σ_{g, e ≤ B} μ(e) 1[ge ∣ n] H(g) = H(n)` for `1 ≤ n ≤ B`.
* `sum_pairs_gcd_eq`: `Σ_{x,y} F((a₁,a₂), (b₁,b₂), x, y)` equals
  `Σ_{g₁,g₂,e₁,e₂} μ(e₁)μ(e₂) Σ_{x,y} 1[g₁e₁ ∣ a₁, a₂; g₂e₂ ∣ b₁, b₂] F(g₁, g₂, x, y)`.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace Young.Hybrid







end Young.Hybrid



open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open Young
open Young.Hybrid

open scoped Classical in
/-- **Möbius fixes a gcd**: `Σ_{g, e ≤ B} μ(e) 1[ge ∣ n] H(g) = H(n)` for `1 ≤ n ≤ B`. -/
theorem solution {n B : ℕ} (hn : n ≠ 0) (hnB : n ≤ B) (H : ℕ → ℂ) :
    ∑ g ∈ Icc 1 B, ∑ e ∈ Icc 1 B, (μ e : ℂ) * (if g * e ∣ n then H g else 0) = H n := by
  have hg : ∀ g ∈ Icc 1 B, ∑ e ∈ Icc 1 B, (μ e : ℂ) * (if g * e ∣ n then H g else 0) =
      if g = n then H g else 0 := by
    intro g hgB
    have hg1 : 1 ≤ g := (mem_Icc.1 hgB).1
    by_cases hgn : g ∣ n
    · have e1 : ∑ e ∈ Icc 1 B, (μ e : ℂ) * (if g * e ∣ n then H g else 0) =
          H g * ∑ e ∈ (n / g).divisors, (μ e : ℂ) := by
        rw [mul_sum, ← sum_filter_add_sum_filter_not (Icc 1 B) (fun e ↦ g * e ∣ n)]
        rw [sum_eq_zero (s := (Icc 1 B).filter fun e ↦ ¬ g * e ∣ n)
          fun e he ↦ by rw [if_neg (mem_filter.1 he).2, mul_zero], add_zero]
        rw [sum_congr rfl fun e he ↦ by rw [if_pos (mem_filter.1 he).2, mul_comm]]
        refine sum_congr ?_ fun _ _ ↦ rfl
        ext e
        simp only [mem_filter, mem_Icc, Nat.mem_divisors]
        have hq : n / g ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hgn) hg1).ne'
        constructor
        · rintro ⟨-, h⟩
          exact ⟨(Nat.dvd_div_iff_mul_dvd hgn).2 h, hq⟩
        · rintro ⟨h, -⟩
          have h' := (Nat.dvd_div_iff_mul_dvd hgn).1 h
          have he0 : e ≠ 0 := by rintro rfl; exact hq (Nat.eq_zero_of_zero_dvd h)
          refine ⟨⟨Nat.one_le_iff_ne_zero.2 he0, ?_⟩, h'⟩
          exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hq) h).trans ((Nat.div_le_self _ _).trans hnB)
      rw [e1, sum_moebius_divisors_eq]
      by_cases h1 : g = n
      · subst h1; simp [Nat.div_self (Nat.pos_of_ne_zero hn)]
      · rw [if_neg h1, if_neg, mul_zero]
        intro h2
        exact h1 (by
          have := Nat.div_mul_cancel hgn
          rw [h2, one_mul] at this
          exact this)
    · rw [if_neg (show ¬ g = n from fun h ↦ hgn (h ▸ dvd_rfl))]
      exact sum_eq_zero fun e _ ↦ by
        rw [if_neg (fun h ↦ hgn (dvd_trans (dvd_mul_right g e) h)), mul_zero]
  rw [sum_congr rfl hg, sum_ite_eq' (Icc 1 B) n H]
  rw [if_pos (mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hn, hnB⟩)]
