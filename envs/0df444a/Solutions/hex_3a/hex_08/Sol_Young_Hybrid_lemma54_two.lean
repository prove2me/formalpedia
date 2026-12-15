-- Prove2me | solution 1 for Young.Hybrid.lemma54_two
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:46:15.381404+00:00
-- url     : https://prove2.me/submissions/7bf1cf7b-317a-451b-9479-e797e58a92ce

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
import Theorems.hex_25.hex_4d.Thm_Young_Hybrid_bilin2_eq
import Theorems.hex_e3.hex_b0.Thm_Young_Hybrid_continuous_famG
import Theorems.hex_c1.hex_d7.Thm_Young_Hybrid_divCoeff_conj
import Theorems.hex_1f.hex_ce.Thm_Young_Hybrid_integrableOn_dyadic
import Theorems.hex_2e.hex_4b.Thm_Young_Hybrid_sum_norm_divCoeff_eq_prime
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







theorem norm_bilin2_le {M₁ M₂ : ℝ} {B : ℕ} (hB : ⌊M₁⌋₊ ≤ B) (γ₁ γ₂ L : ℕ × ℕ → ℂ) :
    ‖bilin2 M₁ M₂ γ₁ γ₂ L‖ ≤ ∑ e ∈ range (B + 1),
      (‖∑ x ∈ pairs M₁, divCoeff e γ₁ x * L x‖ ^ 2 +
        ‖∑ x ∈ pairs M₂, divCoeff e (fun y ↦ (starRingEnd ℂ) (γ₂ y)) x * L x‖ ^ 2) / 2 := by
  rw [bilin2_eq hB]
  refine (norm_sum_le _ _).trans (sum_le_sum fun e _ ↦ ?_)
  set A := ∑ x ∈ pairs M₁, divCoeff e γ₁ x * L x
  have hB' : ‖∑ y ∈ pairs M₂, divCoeff e γ₂ y * (starRingEnd ℂ) (L y)‖ =
      ‖∑ x ∈ pairs M₂, divCoeff e (fun y ↦ (starRingEnd ℂ) (γ₂ y)) x * L x‖ := by
    rw [← Complex.norm_conj, map_sum]
    congr 1
    refine sum_congr rfl fun y _ ↦ ?_
    rw [map_mul, Complex.conj_conj, divCoeff_conj]
  have hμ : ‖(μ e : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast abs_moebius_le_one
  rw [norm_mul, norm_mul, hB']
  set u := ‖A‖
  set v := ‖∑ x ∈ pairs M₂, divCoeff e (fun y ↦ (starRingEnd ℂ) (γ₂ y)) x * L x‖
  have hu : 0 ≤ u := norm_nonneg _
  have hv : 0 ≤ v := norm_nonneg _
  have h2 : u * v ≤ (u ^ 2 + v ^ 2) / 2 := by nlinarith [sq_nonneg (u - v)]
  calc ‖(μ e : ℂ)‖ * (u * v) ≤ 1 * (u * v) :=
        mul_le_mul_of_nonneg_right hμ (mul_nonneg hu hv)
    _ ≤ _ := by rw [one_mul]; exact h2





variable {Θ : ThetaSel}

theorem bilinG2_le (Q : ℝ) (k : ℕ) {M₁ M₂ : ℝ} {B : ℕ} (hB : ⌊M₁⌋₊ ≤ B)
    (γ₁ γ₂ : ℕ × ℕ → ℂ) (t : ℝ) :
    bilinG2 Θ Q k M₁ M₂ γ₁ γ₂ t ≤ ∑ e ∈ range (B + 1),
      (famG Θ Q k M₁ (divCoeff e γ₁) t +
        famG Θ Q k M₂ (divCoeff e (fun y ↦ (starRingEnd ℂ) (γ₂ y))) t) / 2 := by
  classical
  unfold bilinG2 famG
  calc _ ≤ ∑ q ∈ moduli Q k, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ∑ θ : DirichletCharacter ℂ k, ∑ e ∈ range (B + 1),
          (‖∑ x ∈ pairs M₁, divCoeff e γ₁ x * lamΘ Θ χ θ t x‖ ^ 2 +
            ‖∑ x ∈ pairs M₂, divCoeff e (fun y ↦ (starRingEnd ℂ) (γ₂ y)) x *
              lamΘ Θ χ θ t x‖ ^ 2) / 2 :=
        sum_le_sum fun q _ ↦ sum_le_sum fun χ _ ↦ sum_le_sum fun θ _ ↦ norm_bilin2_le hB _ _ _
    _ = ∑ e ∈ range (B + 1), ∑ q ∈ moduli Q k,
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, ∑ θ : DirichletCharacter ℂ k,
          (‖∑ x ∈ pairs M₁, divCoeff e γ₁ x * lamΘ Θ χ θ t x‖ ^ 2 +
            ‖∑ x ∈ pairs M₂, divCoeff e (fun y ↦ (starRingEnd ℂ) (γ₂ y)) x *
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





end Young.Hybrid



open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

/-- **Lemma 5.4 with two sizes.** -/
theorem solution {Q T M₁ M₂ D₁ D₂ : ℝ} {k : ℕ} (h₁ : YoungBound Θ Q k T M₁ D₁)
    (h₂ : YoungBound Θ Q k T M₂ D₂) (γ₁ γ₂ : ℕ × ℕ → ℂ) :
    bilinSum2 Θ Q k T M₁ M₂ γ₁ γ₂ ≤
      D₁ / 2 * ∑ x ∈ pairs M₁, (#(x.1 * x.2).divisors : ℝ) * ‖γ₁ x‖ ^ 2 +
        D₂ / 2 * ∑ x ∈ pairs M₂, (#(x.1 * x.2).divisors : ℝ) * ‖γ₂ x‖ ^ 2 := by
  set B := max ⌊M₁⌋₊ ⌊M₂⌋₊
  have hB₁ : ⌊M₁⌋₊ ≤ B := le_max_left _ _
  have hB₂ : ⌊M₂⌋₊ ≤ B := le_max_right _ _
  set γ₂' : ℕ × ℕ → ℂ := fun y ↦ (starRingEnd ℂ) (γ₂ y)
  have hI : ∀ (M : ℝ) (β : ℕ × ℕ → ℂ),
      Integrable (famG Θ Q k M β) (volume.restrict (dyadic T)) :=
    fun M β ↦ integrableOn_dyadic (continuous_famG _ _ _ β) T
  have hJ : ∀ e, Integrable (fun t ↦ (famG Θ Q k M₁ (divCoeff e γ₁) t +
      famG Θ Q k M₂ (divCoeff e γ₂') t) / 2) (volume.restrict (dyadic T)) :=
    fun e ↦ ((hI _ _).add (hI _ _)).div_const 2
  have step1 : bilinSum2 Θ Q k T M₁ M₂ γ₁ γ₂ ≤ ∑ e ∈ range (B + 1),
      (youngSum Θ Q k T M₁ (divCoeff e γ₁) + youngSum Θ Q k T M₂ (divCoeff e γ₂')) / 2 := by
    unfold bilinSum2
    have e1 : ∑ e ∈ range (B + 1),
        (youngSum Θ Q k T M₁ (divCoeff e γ₁) + youngSum Θ Q k T M₂ (divCoeff e γ₂')) / 2 =
        ∫ t in dyadic T, ∑ e ∈ range (B + 1),
          (famG Θ Q k M₁ (divCoeff e γ₁) t + famG Θ Q k M₂ (divCoeff e γ₂') t) / 2 := by
      rw [integral_finsetSum _ fun e _ ↦ hJ e]
      refine sum_congr rfl fun e _ ↦ ?_
      rw [integral_div, integral_add (hI _ _) (hI _ _)]
      rfl
    rw [e1]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t ↦ ?_)
      (integrable_finsetSum _ fun e _ ↦ hJ e) (Filter.Eventually.of_forall fun t ↦ ?_)
    · unfold bilinG2; positivity
    · exact bilinG2_le Q k hB₁ γ₁ γ₂ t
  have hn : ∀ x, ‖γ₂' x‖ = ‖γ₂ x‖ := fun x ↦ Complex.norm_conj _
  have step2 : ∑ e ∈ range (B + 1),
      (youngSum Θ Q k T M₁ (divCoeff e γ₁) + youngSum Θ Q k T M₂ (divCoeff e γ₂')) / 2 ≤
      ∑ e ∈ range (B + 1), (D₁ / 2 * ∑ x ∈ pairs M₁, ‖divCoeff e γ₁ x‖ ^ 2 +
        D₂ / 2 * ∑ x ∈ pairs M₂, ‖divCoeff e γ₂' x‖ ^ 2) := by
    refine sum_le_sum fun e _ ↦ ?_
    have := add_le_add (h₁ (divCoeff e γ₁)) (h₂ (divCoeff e γ₂'))
    linarith
  refine step1.trans (step2.trans (le_of_eq ?_))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_norm_divCoeff_eq_prime hB₁,
    sum_norm_divCoeff_eq_prime hB₂]
  simp_rw [hn]
