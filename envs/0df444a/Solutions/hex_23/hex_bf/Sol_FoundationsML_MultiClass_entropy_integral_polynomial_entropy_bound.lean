-- Prove2me | solution 1 for FoundationsML.MultiClass.entropy_integral_polynomial_entropy_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:23:54.899452+00:00
-- url     : https://prove2.me/submissions/7a912698-57cc-47d8-aa9a-b48f518ced5c

import Mathlib

open Real

theorem solution (α D δ ε r : ℝ) (n : ℕ) (hα0 : 0 < α) (hα2 : α < 2) (hD : 0 < D)
    (hδ : 0 < δ) (hε : 0 < ε) (hr : 0 < r) (hn : 0 < n) (H : ℝ → ℝ)
    (hHD : ∀ u > 0, H u ≤ D * u ^ (-α))
    (hcond : (1 / ((n : ℝ) * δ ^ α)) ^ (2 / (2 + α)) ≤ ε) :
    (1 / Real.sqrt n) * ∫ u in (0 : ℝ)..Real.sqrt (2 * r),
        Real.sqrt (H (δ * Real.sqrt ε * u / (2 * Real.sqrt r))) ≤
      Real.sqrt D * 2 ^ (1 / 2 + α / 4) / (1 - α / 2) * Real.sqrt (r * ε) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set c : ℝ := δ * Real.sqrt ε / (2 * Real.sqrt r) with hc
  have hcpos : 0 < c := by positivity
  set A : ℝ := Real.sqrt (2 * r) with hA
  have hApos : 0 < A := by positivity
  have hb : 0 < 1 - α / 2 := by linarith
  have hRHS : 0 ≤ Real.sqrt D * 2 ^ (1 / 2 + α / 4) / (1 - α / 2) * Real.sqrt (r * ε) := by
    positivity
  have hfun : (fun u => Real.sqrt (H (δ * Real.sqrt ε * u / (2 * Real.sqrt r)))) =
      fun u => Real.sqrt (H (c * u)) := by
    funext u; rw [hc]; ring_nf
  rw [hfun]
  -- pointwise bound
  have hpt : ∀ u ∈ Set.Ioo 0 A, Real.sqrt (H (c * u)) ≤
      Real.sqrt D * c ^ (-α / 2) * u ^ (-α / 2) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have h1 := hHD (c * u) (by positivity)
    calc Real.sqrt (H (c * u)) ≤ Real.sqrt (D * (c * u) ^ (-α)) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt D * c ^ (-α / 2) * u ^ (-α / 2) := by
        rw [Real.sqrt_mul hD.le, Real.sqrt_eq_rpow ((c * u) ^ (-α)), ← Real.rpow_mul (by positivity),
          Real.mul_rpow hcpos.le hu0.le]
        ring_nf
  have hgint : IntervalIntegrable (fun u => Real.sqrt D * c ^ (-α / 2) * u ^ (-α / 2))
      MeasureTheory.volume 0 A :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  have hgval : ∫ u in (0 : ℝ)..A, Real.sqrt D * c ^ (-α / 2) * u ^ (-α / 2) =
      Real.sqrt D * c ^ (-α / 2) * (A ^ (1 - α / 2) / (1 - α / 2)) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
    congr 1
    rw [Real.zero_rpow (by linarith)]
    ring_nf
  have hmain : ∫ u in (0 : ℝ)..A, Real.sqrt (H (c * u)) ≤
      Real.sqrt D * c ^ (-α / 2) * (A ^ (1 - α / 2) / (1 - α / 2)) := by
    by_cases hi : IntervalIntegrable (fun u => Real.sqrt (H (c * u))) MeasureTheory.volume 0 A
    · rw [← hgval]
      exact intervalIntegral.integral_mono_on_of_le_Ioo hApos.le hi hgint hpt
    · rw [intervalIntegral.integral_undef hi]; positivity
  -- arithmetic
  have hcpow : c ^ (-α / 2) = δ ^ (-α / 2) * ε ^ (-α / 4) * 2 ^ (α / 2) * r ^ (α / 4) := by
    rw [hc, Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hδ.le (by positivity),
      Real.mul_rpow (by norm_num) (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hε.le, ← Real.rpow_mul hr.le, div_eq_mul_inv, mul_inv,
      ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_neg hr.le]
    ring_nf
  have hApow : A ^ (1 - α / 2) = 2 ^ (1 / 2 - α / 4) * r ^ (1 / 2 - α / 4) := by
    rw [hA, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      Real.mul_rpow (by norm_num) hr.le]
    rw [show (1:ℝ)/2 * (1 - α/2) = 1/2 - α/4 by ring]
  -- key: 1/√n * δ^(-α/2) ≤ ε^((2+α)/4)
  have hkey : 1 / Real.sqrt n * δ ^ (-α / 2) ≤ ε ^ ((2 + α) / 4) := by
    have h1 := Real.rpow_le_rpow (by positivity) hcond (by positivity : (0:ℝ) ≤ (2 + α) / 4)
    rw [← Real.rpow_mul (by positivity)] at h1
    rw [show 2 / (2 + α) * ((2 + α) / 4) = (1:ℝ)/2 by field_simp; ring] at h1
    convert h1 using 1
    rw [Real.div_rpow (by norm_num) (by positivity), Real.one_rpow,
      Real.mul_rpow hnpos.le (by positivity), ← Real.rpow_mul hδ.le, Real.sqrt_eq_rpow]
    rw [show -α/2 = -(α * (1/2)) by ring, Real.rpow_neg hδ.le]
    field_simp
  have hsq : Real.sqrt (r * ε) = r ^ ((1:ℝ)/2) * ε ^ ((1:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow hr.le hε.le]
  calc 1 / Real.sqrt n * ∫ u in (0 : ℝ)..A, Real.sqrt (H (c * u))
      ≤ 1 / Real.sqrt n * (Real.sqrt D * c ^ (-α / 2) * (A ^ (1 - α / 2) / (1 - α / 2))) := by
        gcongr
    _ = Real.sqrt D * 2 ^ (1 / 2 + α / 4) / (1 - α / 2) * r ^ ((1:ℝ)/2) * ε ^ (-α / 4) *
          (1 / Real.sqrt n * δ ^ (-α / 2)) := by
        rw [hcpow, hApow]
        have e2 : (2:ℝ) ^ (α / 2) * 2 ^ (1 / 2 - α / 4) = 2 ^ (1 / 2 + α / 4) := by
          rw [← Real.rpow_add (by norm_num)]; ring_nf
        have er : r ^ (α / 4) * r ^ (1 / 2 - α / 4) = r ^ ((1:ℝ)/2) := by
          rw [← Real.rpow_add hr]; ring_nf
        rw [← e2, ← er]; field_simp
    _ ≤ Real.sqrt D * 2 ^ (1 / 2 + α / 4) / (1 - α / 2) * r ^ ((1:ℝ)/2) * ε ^ (-α / 4) *
          ε ^ ((2 + α) / 4) := by gcongr
    _ = Real.sqrt D * 2 ^ (1 / 2 + α / 4) / (1 - α / 2) * Real.sqrt (r * ε) := by
        rw [hsq, mul_assoc _ (ε ^ (-α / 4)), ← Real.rpow_add hε]; ring_nf
