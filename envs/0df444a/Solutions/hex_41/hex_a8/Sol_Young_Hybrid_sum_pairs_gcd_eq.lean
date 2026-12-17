-- Prove2me | solution 1 for Young.Hybrid.sum_pairs_gcd_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:54:00.347775+00:00
-- url     : https://prove2.me/submissions/6022d903-ae4d-47e4-ba89-23cf496e212b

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
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
import Theorems.hex_3b.hex_5a.Thm_Young_Hybrid_sum_moebius_gcd_eq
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



theorem gcd_le_floor {N : ℝ} {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N) :
    Nat.gcd x.1 y.1 ≤ ⌊N⌋₊ ∧ Nat.gcd x.2 y.2 ≤ ⌊N⌋₊ ∧ Nat.gcd x.1 y.1 ≠ 0 ∧
      Nat.gcd x.2 y.2 ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := mem_pairs hx
  have hb1 : x.1 ≤ ⌊N⌋₊ := Nat.le_floor (by
    have : (x.1 : ℝ) ≤ x.1 * x.2 := by
      have : (1 : ℝ) ≤ x.2 := by exact_mod_cast h2
      nlinarith [show (0 : ℝ) ≤ x.1 from Nat.cast_nonneg _]
    linarith)
  have hb2 : x.2 ≤ ⌊N⌋₊ := Nat.le_floor (by
    have : (x.2 : ℝ) ≤ x.1 * x.2 := by
      have : (1 : ℝ) ≤ x.1 := by exact_mod_cast h1
      nlinarith [show (0 : ℝ) ≤ x.2 from Nat.cast_nonneg _]
    linarith)
  refine ⟨(Nat.gcd_le_left _ (by omega)).trans hb1, (Nat.gcd_le_left _ (by omega)).trans hb2,
    ?_, ?_⟩
  · exact (Nat.gcd_pos_of_pos_left _ (by omega)).ne'
  · exact (Nat.gcd_pos_of_pos_left _ (by omega)).ne'



end Young.Hybrid



open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open Young
open Young.Hybrid

open scoped Classical in
/-- **The gcds fixed by Möbius**: with `B = ⌊N⌋`, `Σ_{x,y} F((a₁,a₂), (b₁,b₂), x, y)` equals
`Σ_{g₁,g₂,e₁,e₂ ≤ B} μ(e₁)μ(e₂) Σ_{x,y} 1[g₁e₁ ∣ a₁, a₂] 1[g₂e₂ ∣ b₁, b₂] F(g₁, g₂, x, y)`. -/
theorem solution (N : ℝ) (F : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ → ℂ) :
    ∑ x ∈ pairs N, ∑ y ∈ pairs N, F (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y =
      ∑ g₁ ∈ Icc 1 ⌊N⌋₊, ∑ g₂ ∈ Icc 1 ⌊N⌋₊, ∑ e₁ ∈ Icc 1 ⌊N⌋₊, ∑ e₂ ∈ Icc 1 ⌊N⌋₊,
        (μ e₁ : ℂ) * (μ e₂ : ℂ) * ∑ x ∈ pairs N, ∑ y ∈ pairs N,
          if g₁ * e₁ ∣ x.1 ∧ g₁ * e₁ ∣ y.1 ∧ g₂ * e₂ ∣ x.2 ∧ g₂ * e₂ ∣ y.2 then F g₁ g₂ x y
          else 0 := by
  set B := ⌊N⌋₊
  have hpt : ∀ x ∈ pairs N, ∀ y ∈ pairs N, F (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y =
      ∑ g₁ ∈ Icc 1 B, ∑ g₂ ∈ Icc 1 B, ∑ e₁ ∈ Icc 1 B, ∑ e₂ ∈ Icc 1 B,
        (μ e₁ : ℂ) * (μ e₂ : ℂ) *
          if g₁ * e₁ ∣ x.1 ∧ g₁ * e₁ ∣ y.1 ∧ g₂ * e₂ ∣ x.2 ∧ g₂ * e₂ ∣ y.2 then F g₁ g₂ x y
          else 0 := by
    intro x hx y hy
    obtain ⟨h1, h2, h3, h4⟩ := gcd_le_floor hx hy
    rw [← sum_moebius_gcd_eq h3 h1 fun g₁ ↦ F g₁ (Nat.gcd x.2 y.2) x y]
    refine sum_congr rfl fun g₁ _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun e₁ _ ↦ ?_
    rw [← sum_moebius_gcd_eq h4 h2 fun g₂ ↦
      (μ e₁ : ℂ) * (if g₁ * e₁ ∣ Nat.gcd x.1 y.1 then F g₁ g₂ x y else 0)]
    refine sum_congr rfl fun g₂ _ ↦ sum_congr rfl fun e₂ _ ↦ ?_
    simp only [Nat.dvd_gcd_iff]
    split_ifs <;> simp_all <;> ring
  rw [sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ hpt x hx y hy, ← sum_product']
  rw [sum_comm (s := pairs N ×ˢ pairs N)]
  refine sum_congr rfl fun g₁ _ ↦ ?_
  rw [sum_comm (s := pairs N ×ˢ pairs N)]
  refine sum_congr rfl fun g₂ _ ↦ ?_
  rw [sum_comm (s := pairs N ×ˢ pairs N)]
  refine sum_congr rfl fun e₁ _ ↦ ?_
  rw [sum_comm (s := pairs N ×ˢ pairs N)]
  refine sum_congr rfl fun e₂ _ ↦ ?_
  rw [← sum_product' (s := pairs N) (t := pairs N), mul_sum]
