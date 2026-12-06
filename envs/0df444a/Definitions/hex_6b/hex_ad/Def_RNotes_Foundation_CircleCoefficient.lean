-- Prove2me | Definitions.hex_6b.hex_ad.Def_RNotes_Foundation_CircleCoefficient
-- name    : RNotes_Foundation_CircleCoefficient
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:39:21.858581+00:00
-- url     : https://prove2.me/theorems/6bad0536-ce5f-50c2-958d-48c7d02ed770
-- title:
--   Lost Notebook formalization support module Foundation.CircleCoefficient
-- statement:
--   Support module `RNotes.Foundation.CircleCoefficient` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 2 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Foundation.CircleCoefficient of the rnote repository at 10f18208.

import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Constant-term extraction by a circle integral

For an absolutely summable (generalised) Laurent series on the circle |z| = r,
the contour integral of the series times z⁻¹ equals 2πi times the sum of the
coefficients whose exponent is 0. Used to extract the z⁰ coefficient of a
product of bilateral q-series (Entry 4.2.2 via Kronecker's identity).

MASTER 2026-09-25.
-/

namespace RNotes.Foundation.CircleCoefficient
open Complex MeasureTheory Filter Real Metric
open scoped Real

/-- Constant coefficient of a bilateral series via the circle integral. -/
theorem circle_coeff_zero (d : ℤ → ℂ) {r : ℝ} (hr : 0 < r)
    (hs : Summable fun m : ℤ => ‖d m‖ * r ^ m) :
    (∮ z in C(0, r), (∑' m : ℤ, d m * z ^ m) * z⁻¹) = 2 * π * I * d 0 := by
  have hne : ∀ θ : ℝ, circleMap 0 r θ ≠ 0 := fun θ => circleMap_ne_center hr.ne'
  have hterm : ∀ m : ℤ, (∮ z in C(0, r), d m * z ^ m * z⁻¹) =
      if m = 0 then 2 * π * I * d 0 else 0 := by
    intro m
    have e : (∮ z in C(0, r), d m * z ^ m * z⁻¹) = ∮ z in C(0, r), d m * (z - 0) ^ (m - 1) := by
      apply circleIntegral.integral_congr hr.le
      intro z hz
      have hz0 : z ≠ 0 := by
        rintro rfl; simp [abs_of_pos hr] at hz; exact hr.ne' hz.symm
      simp only [sub_zero]
      rw [zpow_sub_one₀ hz0]; ring
    rw [e, circleIntegral.integral_const_mul]
    split_ifs with hm
    · subst hm
      have := circleIntegral.integral_sub_inv_of_mem_ball (c := 0) (w := 0) (R := r)
        (by simpa using hr)
      simp only [zero_sub, zpow_neg_one]
      rw [this]; ring
    · rw [circleIntegral.integral_sub_zpow_of_ne (by omega), mul_zero]
  have hsz : ∀ θ : ℝ, Summable fun m : ℤ => d m * circleMap 0 r θ ^ m := by
    intro θ
    refine Summable.of_norm_bounded hs fun m => ?_
    rw [norm_mul, norm_zpow, norm_circleMap_zero, abs_of_pos hr]
  have H : HasSum (fun m : ℤ => ∮ z in C(0, r), d m * z ^ m * z⁻¹)
      (∮ z in C(0, r), (∑' m : ℤ, d m * z ^ m) * z⁻¹) := by
    unfold circleIntegral
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun m _ => ‖d m‖ * r ^ m) (fun m => ?_) (fun m => ?_) ?_ ?_ ?_
    · apply Continuous.aestronglyMeasurable
      simp only [deriv_circleMap, smul_eq_mul]
      exact ((continuous_circleMap 0 r).mul continuous_const).mul
        ((continuous_const.mul ((continuous_circleMap 0 r).zpow₀ m fun θ => Or.inl (hne θ))).mul
          ((continuous_circleMap 0 r).inv₀ hne))
    · refine Eventually.of_forall fun θ _ => ?_
      simp only [deriv_circleMap, smul_eq_mul, norm_mul, norm_zpow, norm_inv,
        norm_circleMap_zero, abs_of_pos hr, norm_I, mul_one]
      field_simp
      rfl
    · exact Eventually.of_forall fun _ _ => hs
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun θ _ => ?_
      simp only [deriv_circleMap, smul_eq_mul]
      exact ((hsz θ).hasSum.mul_right _).mul_left _
  rw [← H.tsum_eq, tsum_eq_single 0 (fun m hm => by rw [hterm, if_neg hm])]
  rw [hterm, if_pos rfl]

/-- General form: countable index, integer exponents. -/
theorem circle_coeff_gen {ι : Type*} [Countable ι] (d : ι → ℂ) (e : ι → ℤ) {r : ℝ} (hr : 0 < r)
    (hs : Summable fun i : ι => ‖d i‖ * r ^ e i) :
    (∮ z in C(0, r), (∑' i : ι, d i * z ^ e i) * z⁻¹) =
      2 * π * I * ∑' i : ι, if e i = 0 then d i else 0 := by
  have hne : ∀ θ : ℝ, circleMap 0 r θ ≠ 0 := fun θ => circleMap_ne_center hr.ne'
  have hterm : ∀ i : ι, (∮ z in C(0, r), d i * z ^ e i * z⁻¹) =
      2 * π * I * (if e i = 0 then d i else 0) := by
    intro i
    have ee : (∮ z in C(0, r), d i * z ^ e i * z⁻¹) =
        ∮ z in C(0, r), d i * (z - 0) ^ (e i - 1) := by
      apply circleIntegral.integral_congr hr.le
      intro z hz
      have hz0 : z ≠ 0 := by
        rintro rfl; simp [abs_of_pos hr] at hz; exact hr.ne' hz.symm
      simp only [sub_zero]
      rw [zpow_sub_one₀ hz0]; ring
    rw [ee, circleIntegral.integral_const_mul]
    split_ifs with hm
    · rw [hm]
      have := circleIntegral.integral_sub_inv_of_mem_ball (c := 0) (w := 0) (R := r)
        (by simpa using hr)
      simp only [zero_sub, zpow_neg_one]
      rw [this]; ring
    · rw [circleIntegral.integral_sub_zpow_of_ne (by omega), mul_zero, mul_zero]
  have hsz : ∀ θ : ℝ, Summable fun i : ι => d i * circleMap 0 r θ ^ e i := by
    intro θ
    refine Summable.of_norm_bounded hs fun i => ?_
    rw [norm_mul, norm_zpow, norm_circleMap_zero, abs_of_pos hr]
  have H : HasSum (fun i : ι => ∮ z in C(0, r), d i * z ^ e i * z⁻¹)
      (∮ z in C(0, r), (∑' i : ι, d i * z ^ e i) * z⁻¹) := by
    unfold circleIntegral
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun i _ => ‖d i‖ * r ^ e i) (fun i => ?_) (fun i => ?_) ?_ ?_ ?_
    · apply Continuous.aestronglyMeasurable
      simp only [deriv_circleMap, smul_eq_mul]
      exact ((continuous_circleMap 0 r).mul continuous_const).mul
        ((continuous_const.mul ((continuous_circleMap 0 r).zpow₀ (e i) fun θ => Or.inl (hne θ))).mul
          ((continuous_circleMap 0 r).inv₀ hne))
    · refine Eventually.of_forall fun θ _ => ?_
      simp only [deriv_circleMap, smul_eq_mul, norm_mul, norm_zpow, norm_inv,
        norm_circleMap_zero, abs_of_pos hr, norm_I, mul_one]
      field_simp
      rfl
    · exact Eventually.of_forall fun _ _ => hs
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun θ _ => ?_
      simp only [deriv_circleMap, smul_eq_mul]
      exact ((hsz θ).hasSum.mul_right _).mul_left _
  rw [← H.tsum_eq, tsum_congr hterm, tsum_mul_left]

end RNotes.Foundation.CircleCoefficient


