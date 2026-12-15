-- Prove2me | solution 1 for Young.Hybrid.lemma54
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:47:02.279795+00:00
-- url     : https://prove2.me/submissions/5af3a142-6325-45fb-921a-a10b7d4ab866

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
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_e3.hex_b0.Thm_Young_Hybrid_continuous_famG
import Theorems.hex_1f.hex_ce.Thm_Young_Hybrid_integrableOn_dyadic
import Theorems.hex_f6.hex_4d.Thm_Young_Hybrid_mem_pairs_le_floor
import Theorems.hex_99.hex_c2.Thm_Young_Hybrid_norm_bilin_le
import Mathlib

/-!
# Young's Lemma 5.4: removing the coprimality `(a₁b₁, a₂b₂) = 1`

For coefficients `γ⁽¹⁾, γ⁽²⁾` on the pairs of size `M`, Young's Lemma 5.4 bounds

`S_γ = ∫ ∑_q ∑*_χ ∑_θ |∑_{(a₁b₁, a₂b₂) = 1} γ⁽¹⁾_{a₁,b₁} γ⁽²⁾_{a₂,b₂} λ_{χθ,t}(a₁, b₁) \bar{λ_{χθ,t}(a₂, b₂)}| dt`

by `Δ(Q, k, T, M)` times the norms of the `γ⁽ⁱ⁾`. Young's proof: detect `(a₁b₁, a₂b₂) = 1` by
Möbius inversion, so the sum factors as `∑_e μ(e) A₁(e) \bar{A₂(e)}`, and use
`|A₁ A₂| ≤ (|A₁|² + |A₂|²)/2`. We use a single Möbius variable `e ∣ (a₁b₁, a₂b₂)` (Young uses four);
the loss is the divisor function, which the divisor bound makes `≪ M^ε`.

`lemma54`: `S_γ ≤ (D/2) ∑_{(a,b)} τ(ab) (|γ⁽¹⁾_{a,b}|² + |γ⁽²⁾_{a,b}|²)` when `Δ_Θ(Q, k, T, M) ≤ D`,
for every selection `Θ`. We use the dyadic range `T/2 ≤ |t| ≤ T` of our norms (Young prints
`[-T, T]` here, a harmless mismatch: cover `[-T, T]` dyadically).
-/

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Young.Hybrid



















variable {Θ : ThetaSel}

theorem bilinG_le (Q : ℝ) (k : ℕ) (M : ℝ) (γ₁ γ₂ : ℕ × ℕ → ℂ) (t : ℝ) :
    bilinG Θ Q k M γ₁ γ₂ t ≤ ∑ e ∈ range (⌊M⌋₊ + 1),
      (famG Θ Q k M (divCoeff e γ₁) t +
        famG Θ Q k M (divCoeff e (fun y ↦ (starRingEnd ℂ) (γ₂ y))) t) / 2 := by
  classical
  unfold bilinG famG
  calc _ ≤ ∑ q ∈ moduli Q k, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ∑ θ : DirichletCharacter ℂ k, ∑ e ∈ range (⌊M⌋₊ + 1),
          (‖∑ x ∈ pairs M, divCoeff e γ₁ x * lamΘ Θ χ θ t x‖ ^ 2 +
            ‖∑ x ∈ pairs M, divCoeff e (fun y ↦ (starRingEnd ℂ) (γ₂ y)) x *
              lamΘ Θ χ θ t x‖ ^ 2) / 2 :=
        sum_le_sum fun q _ ↦ sum_le_sum fun χ _ ↦ sum_le_sum fun θ _ ↦ norm_bilin_le _ _ _ _
    _ = ∑ e ∈ range (⌊M⌋₊ + 1), ∑ q ∈ moduli Q k,
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, ∑ θ : DirichletCharacter ℂ k,
          (‖∑ x ∈ pairs M, divCoeff e γ₁ x * lamΘ Θ χ θ t x‖ ^ 2 +
            ‖∑ x ∈ pairs M, divCoeff e (fun y ↦ (starRingEnd ℂ) (γ₂ y)) x *
              lamΘ Θ χ θ t x‖ ^ 2) / 2 := by
        exact (sum_congr rfl fun q _ ↦ (sum_congr rfl fun χ _ ↦ sum_comm).trans sum_comm).trans
          sum_comm
    _ = _ := by
        refine sum_congr rfl fun e _ ↦ ?_
        rw [← sum_add_distrib, sum_div]
        refine sum_congr rfl fun q _ ↦ ?_
        rw [← sum_add_distrib, sum_div]
        refine sum_congr rfl fun χ _ ↦ ?_
        rw [← sum_add_distrib, sum_div]

theorem sum_norm_divCoeff_eq {M : ℝ} (γ : ℕ × ℕ → ℂ) :
    ∑ e ∈ range (⌊M⌋₊ + 1), ∑ x ∈ pairs M, ‖divCoeff e γ x‖ ^ 2 =
      ∑ x ∈ pairs M, (#(x.1 * x.2).divisors : ℝ) * ‖γ x‖ ^ 2 := by
  classical
  rw [sum_comm]
  refine sum_congr rfl fun x hx ↦ ?_
  obtain ⟨hm1, hmB⟩ := mem_pairs_le_floor hx
  have hs : (range (⌊M⌋₊ + 1)).filter (fun e ↦ e ∣ x.1 * x.2) = (x.1 * x.2).divisors := by
    ext e
    rw [mem_filter, mem_range, Nat.mem_divisors]
    constructor
    · rintro ⟨-, h⟩; exact ⟨h, by omega⟩
    · rintro ⟨h, -⟩
      have := Nat.le_of_dvd (by omega) h
      exact ⟨by omega, h⟩
  calc ∑ e ∈ range (⌊M⌋₊ + 1), ‖divCoeff e γ x‖ ^ 2
      = ∑ e ∈ range (⌊M⌋₊ + 1), if e ∣ x.1 * x.2 then ‖γ x‖ ^ 2 else 0 :=
        sum_congr rfl fun e _ ↦ by unfold divCoeff; split_ifs <;> simp
    _ = _ := by rw [← sum_filter, hs, sum_const, nsmul_eq_mul]





end Young.Hybrid



open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

/-- **Young's Lemma 5.4.** If `Δ_Θ(Q, k, T, M) ≤ D` then
`S_γ ≤ (D/2) ∑_{(a,b)} τ(ab) (|γ⁽¹⁾_{a,b}|² + |γ⁽²⁾_{a,b}|²)`. -/
theorem solution {Q T M D : ℝ} {k : ℕ} (h : YoungBound Θ Q k T M D)
    (γ₁ γ₂ : ℕ × ℕ → ℂ) :
    bilinSum Θ Q k T M γ₁ γ₂ ≤
      D / 2 * ∑ x ∈ pairs M, (#(x.1 * x.2).divisors : ℝ) * (‖γ₁ x‖ ^ 2 + ‖γ₂ x‖ ^ 2) := by
  set γ₂' : ℕ × ℕ → ℂ := fun y ↦ (starRingEnd ℂ) (γ₂ y)
  have hI : ∀ β : ℕ × ℕ → ℂ, Integrable (famG Θ Q k M β) (volume.restrict (dyadic T)) :=
    fun β ↦ integrableOn_dyadic (continuous_famG _ _ _ β) T
  have hJ : ∀ e, Integrable (fun t ↦ (famG Θ Q k M (divCoeff e γ₁) t +
      famG Θ Q k M (divCoeff e γ₂') t) / 2) (volume.restrict (dyadic T)) :=
    fun e ↦ ((hI _).add (hI _)).div_const 2
  have step1 : bilinSum Θ Q k T M γ₁ γ₂ ≤ ∑ e ∈ range (⌊M⌋₊ + 1),
      (youngSum Θ Q k T M (divCoeff e γ₁) + youngSum Θ Q k T M (divCoeff e γ₂')) / 2 := by
    unfold bilinSum
    have e1 : ∑ e ∈ range (⌊M⌋₊ + 1),
        (youngSum Θ Q k T M (divCoeff e γ₁) + youngSum Θ Q k T M (divCoeff e γ₂')) / 2 =
        ∫ t in dyadic T, ∑ e ∈ range (⌊M⌋₊ + 1),
          (famG Θ Q k M (divCoeff e γ₁) t + famG Θ Q k M (divCoeff e γ₂') t) / 2 := by
      rw [integral_finsetSum _ fun e _ ↦ hJ e]
      refine sum_congr rfl fun e _ ↦ ?_
      rw [integral_div, integral_add (hI _) (hI _)]
      rfl
    rw [e1]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t ↦ ?_)
      (integrable_finsetSum _ fun e _ ↦ hJ e) (Filter.Eventually.of_forall fun t ↦ ?_)
    · unfold bilinG; positivity
    · exact bilinG_le Q k M γ₁ γ₂ t
  have hn : ∀ x, ‖γ₂' x‖ = ‖γ₂ x‖ := fun x ↦ Complex.norm_conj _
  have step2 : ∑ e ∈ range (⌊M⌋₊ + 1),
      (youngSum Θ Q k T M (divCoeff e γ₁) + youngSum Θ Q k T M (divCoeff e γ₂')) / 2 ≤
      ∑ e ∈ range (⌊M⌋₊ + 1), D / 2 * (∑ x ∈ pairs M, ‖divCoeff e γ₁ x‖ ^ 2 +
        ∑ x ∈ pairs M, ‖divCoeff e γ₂' x‖ ^ 2) := by
    refine sum_le_sum fun e _ ↦ ?_
    have := add_le_add (h (divCoeff e γ₁)) (h (divCoeff e γ₂'))
    linarith
  refine step1.trans (step2.trans (le_of_eq ?_))
  rw [← mul_sum, sum_add_distrib, sum_norm_divCoeff_eq, sum_norm_divCoeff_eq, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  rw [hn]
  ring
