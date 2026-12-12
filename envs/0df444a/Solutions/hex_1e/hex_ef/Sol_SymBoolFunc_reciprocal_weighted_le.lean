-- Prove2me | solution 1 for SymBoolFunc.reciprocal_weighted_le
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:54.642462+00:00
-- url     : https://prove2.me/submissions/76e76d15-9b3c-47a7-81d0-9f506247a261

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace

section

namespace SymBoolFunc

open Polynomial Finset
open scoped ComplexConjugate

theorem rationalCoeff_convolution (N D : ℂ[X]) (hD : D.coeff 0 ≠ 0) (m : ℕ) :
    ∑ i ∈ range (m + 1), D.coeff i * rationalCoeff N D (m - i) = N.coeff m := by
  have hD' : PowerSeries.constantCoeff (D : PowerSeries ℂ) ≠ 0 := by
    rwa [Polynomial.constantCoeff_coe]
  have h : (D : PowerSeries ℂ) * ((N : PowerSeries ℂ) * (D : PowerSeries ℂ)⁻¹) = N := by
    rw [mul_left_comm, PowerSeries.mul_inv_cancel _ hD', mul_one]
  have := congrArg (PowerSeries.coeff m) h
  rw [PowerSeries.coeff_mul, Polynomial.coeff_coe, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    at this
  simpa [rationalCoeff, Polynomial.coeff_coe] using this

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Metric MeasureTheory
open scoped ComplexConjugate

/-- The reciprocal of a polynomial close to one in a weighted `ℓ¹` norm: if `Θ(0) = 1` and
`∑_{j ≥ 1} |θ_j| W^j ≤ ε < 1`, then `∑_j |[z^j] Θ^{-1}| W^j ≤ 1/(1 - ε)`. -/
theorem reciprocal_weighted_le__sol (Θ : ℂ[X]) (hΘ0 : Θ.coeff 0 = 1) {W ε : ℝ} (hW : 0 ≤ W)
    (hε : ε < 1) (hsum : ∑ j ∈ Icc 1 Θ.natDegree, ‖Θ.coeff j‖ * W ^ j ≤ ε) :
    Summable (fun j ↦ ‖rationalCoeff 1 Θ j‖ * W ^ j) ∧
      ∑' j, ‖rationalCoeff 1 Θ j‖ * W ^ j ≤ 1 / (1 - ε) := by
  set c := rationalCoeff 1 Θ with hc
  set A : ℕ → ℝ := fun i ↦ if 1 ≤ i then ‖Θ.coeff i‖ * W ^ i else 0 with hA
  set B : ℕ → ℝ := fun j ↦ ‖c j‖ * W ^ j with hB
  have hA0 : ∀ i, 0 ≤ A i := fun i ↦ by simp only [hA]; split_ifs <;> positivity
  have hB0 : ∀ j, 0 ≤ B j := fun j ↦ by positivity
  have hΘc : Θ.coeff 0 ≠ 0 := by rw [hΘ0]; exact one_ne_zero
  -- the recursion `c_m = δ_m - ∑_{i=1}^m θ_i c_{m-i}`
  have hrec : ∀ m, B m ≤ (if m = 0 then 1 else 0) +
      ∑ k ∈ range (m + 1), A k * B (m - k) := by
    intro m
    have hconv := rationalCoeff_convolution 1 Θ hΘc m
    rw [sum_range_succ', hΘ0, one_mul, Nat.sub_zero] at hconv
    have hcm : c m = (1 : ℂ[X]).coeff m -
        ∑ i ∈ range m, Θ.coeff (i + 1) * c (m - (i + 1)) := by
      rw [← hconv]; ring
    have h1 : ‖c m‖ ≤ ‖(1 : ℂ[X]).coeff m‖ +
        ∑ i ∈ range m, ‖Θ.coeff (i + 1)‖ * ‖c (m - (i + 1))‖ := by
      rw [hcm]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
      exact le_of_eq (sum_congr rfl fun i _ ↦ norm_mul _ _)
    have h2 : ∑ k ∈ range (m + 1), A k * B (m - k) =
        ∑ i ∈ range m, ‖Θ.coeff (i + 1)‖ * ‖c (m - (i + 1))‖ * W ^ m := by
      rw [sum_range_succ']
      simp only [hA, hB, show ¬ (1 ≤ 0) from by omega, ↓reduceIte, zero_mul, add_zero]
      apply sum_congr rfl; intro i hi
      have hi' := mem_range.mp hi
      simp only [show 1 ≤ i + 1 from by omega, ↓reduceIte]
      rw [show m = (i + 1) + (m - (i + 1)) from by omega, pow_add]
      simp only [Nat.add_sub_cancel_left]
      ring
    rw [h2, hB]
    simp only
    calc ‖c m‖ * W ^ m ≤ (‖(1 : ℂ[X]).coeff m‖ + ∑ i ∈ range m, ‖Θ.coeff (i + 1)‖ *
          ‖c (m - (i + 1))‖) * W ^ m := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ‖(1 : ℂ[X]).coeff m‖ * W ^ m + ∑ i ∈ range m, ‖Θ.coeff (i + 1)‖ *
          ‖c (m - (i + 1))‖ * W ^ m := by rw [add_mul, sum_mul]
      _ ≤ _ := by
          gcongr
          rcases m with _ | m
          · simp
          · simp [coeff_one]
  -- `∑_{m ≤ M} A_m ≤ ε`
  have hAsum : ∀ M, ∑ m ∈ range (M + 1), A m ≤ ε := by
    intro M
    set d := Θ.natDegree
    have h1 : ∑ m ∈ range (M + 1), A m = ∑ m ∈ Icc 1 M, ‖Θ.coeff m‖ * W ^ m := by
      rw [hA, ← sum_filter]
      apply sum_congr _ (fun _ _ ↦ rfl)
      ext m; simp [mem_Icc, mem_range]; omega
    rw [h1]
    calc ∑ m ∈ Icc 1 M, ‖Θ.coeff m‖ * W ^ m ≤ ∑ m ∈ Icc 1 (max M d), ‖Θ.coeff m‖ * W ^ m :=
          sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (le_max_left _ _))
            (fun _ _ _ ↦ by positivity)
      _ = ∑ m ∈ Icc 1 d, ‖Θ.coeff m‖ * W ^ m := by
          symm
          apply sum_subset (Icc_subset_Icc_right (le_max_right _ _))
          intro m hm hnm
          rw [mem_Icc] at hm hnm
          rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]
      _ ≤ ε := hsum
  have hε0 : 0 ≤ ε := (sum_nonneg fun j _ ↦ by positivity).trans hsum
  -- partial sums
  have hpart : ∀ M, ∑ m ∈ range (M + 1), B m ≤ 1 / (1 - ε) := by
    intro M
    set SM := ∑ m ∈ range (M + 1), B m
    have h1 : SM ≤ 1 + ∑ m ∈ range (M + 1), ∑ k ∈ range (m + 1), A k * B (m - k) := by
      calc SM ≤ ∑ m ∈ range (M + 1), ((if m = 0 then 1 else 0) +
            ∑ k ∈ range (m + 1), A k * B (m - k)) := sum_le_sum fun m _ ↦ hrec m
        _ = _ := by rw [sum_add_distrib, sum_ite_eq']; simp
    have h2 : ∑ m ∈ range (M + 1), ∑ k ∈ range (m + 1), A k * B (m - k) ≤ ε * SM := by
      rw [sum_range_diag_flip (M + 1) (fun k j ↦ A k * B j)]
      calc ∑ m ∈ range (M + 1), ∑ k ∈ range (M + 1 - m), A m * B k ≤
            ∑ m ∈ range (M + 1), ∑ k ∈ range (M + 1), A m * B k := by
            apply sum_le_sum; intro m _
            exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
              (fun k _ _ ↦ mul_nonneg (hA0 m) (hB0 k))
        _ = (∑ m ∈ range (M + 1), A m) * SM := by rw [sum_mul_sum]
        _ ≤ ε * SM := mul_le_mul_of_nonneg_right (hAsum M) (sum_nonneg fun j _ ↦ hB0 j)
    have : SM * (1 - ε) ≤ 1 := by nlinarith
    rw [le_div_iff₀ (by linarith)]; exact this
  have hpart' : ∀ n, ∑ i ∈ range n, B i ≤ 1 / (1 - ε) := by
    intro n
    rcases n with _ | n
    · simp only [range_zero, sum_empty]; exact div_nonneg zero_le_one (by linarith)
    · exact hpart n
  exact ⟨summable_of_sum_range_le hB0 hpart', Real.tsum_le_of_sum_range_le hB0 hpart'⟩

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.reciprocal_weighted_le__sol := @SymBoolFunc.reciprocal_weighted_le__sol
