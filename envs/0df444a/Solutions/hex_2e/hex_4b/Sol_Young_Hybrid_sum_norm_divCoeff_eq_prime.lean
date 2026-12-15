-- Prove2me | solution 1 for Young.Hybrid.sum_norm_divCoeff_eq_prime
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:44:59.935736+00:00
-- url     : https://prove2.me/submissions/8061e521-16e7-4922-a7ae-f00a5bd27529

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_d9.hex_01.Def_Young_Hybrid_Lemma54Two
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_f6.hex_4d.Thm_Young_Hybrid_mem_pairs_le_floor
import Mathlib

/-!
# Lemma 5.4 with two sizes

In the blueprint the two sides of the bilinear forms have sizes `M₁ = a₁′b₁′` and `M₂ = a₂′b₂′`,
which need not be equal. The proof of `lemma54` goes through unchanged: detect
`(a₁b₁, a₂b₂) = 1` by Möbius over `e ≤ max(M₁, M₂)` and use `|A₁ A₂| ≤ (|A₁|² + |A₂|²)/2`.

`lemma54_two`: if `Δ_Θ(Q, k, T, M₁) ≤ D₁` and `Δ_Θ(Q, k, T, M₂) ≤ D₂` then
`S_γ ≤ (D₁/2) ∑ τ(ab)|γ⁽¹⁾|² + (D₂/2) ∑ τ(ab)|γ⁽²⁾|²`.
-/

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Young.Hybrid













variable {Θ : ThetaSel}







end Young.Hybrid



open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

/-- `∑_{e ≤ B} ∑ |γ e-part|² = ∑ τ(ab)|γ|²` for any `B ≥ ⌊M⌋`. -/
theorem solution {M : ℝ} {B : ℕ} (hB : ⌊M⌋₊ ≤ B) (γ : ℕ × ℕ → ℂ) :
    ∑ e ∈ range (B + 1), ∑ x ∈ pairs M, ‖divCoeff e γ x‖ ^ 2 =
      ∑ x ∈ pairs M, (#(x.1 * x.2).divisors : ℝ) * ‖γ x‖ ^ 2 := by
  classical
  rw [sum_comm]
  refine sum_congr rfl fun x hx ↦ ?_
  obtain ⟨hm1, hmB⟩ := mem_pairs_le_floor hx
  have hs : (range (B + 1)).filter (fun e ↦ e ∣ x.1 * x.2) = (x.1 * x.2).divisors := by
    ext e
    rw [mem_filter, mem_range, Nat.mem_divisors]
    constructor
    · rintro ⟨-, h⟩; exact ⟨h, by omega⟩
    · rintro ⟨h, -⟩
      have := Nat.le_of_dvd (by omega) h
      exact ⟨by omega, h⟩
  calc ∑ e ∈ range (B + 1), ‖divCoeff e γ x‖ ^ 2
      = ∑ e ∈ range (B + 1), if e ∣ x.1 * x.2 then ‖γ x‖ ^ 2 else 0 :=
        sum_congr rfl fun e _ ↦ by unfold divCoeff; split_ifs <;> simp
    _ = _ := by rw [← sum_filter, hs, sum_const, nsmul_eq_mul]
