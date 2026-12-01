-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.majorization_product
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T03:21:51.536255+00:00
-- url     : https://prove2.me/submissions/6500107d-9a11-4314-8d0c-fe748b1a4db9

import Mathlib

namespace OfflineStochMatch.Attenuation.AbelAux

open MeasureTheory intervalIntegral

/-- Abel summation for integrals: a non-increasing `C¹` weight `λ ≥ 0` preserves nonnegativity of
all cumulative integrals of `φ`. -/
theorem abel_nonneg (lam lam' phi : ℝ → ℝ)
    (hlam : ContinuousOn lam (Set.Icc 0 1))
    (hd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt lam (lam' x) x)
    (hd' : IntervalIntegrable lam' volume 0 1)
    (hdn : ∀ x ∈ Set.Icc (0 : ℝ) 1, lam' x ≤ 0) (h1 : 0 ≤ lam 1)
    (hphi : Continuous phi)
    (hcum : ∀ Z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ∫ x in (0 : ℝ)..Z, phi x) :
    0 ≤ ∫ x in (0 : ℝ)..1, lam x * phi x := by
  set Φ : ℝ → ℝ := fun u => ∫ x in (0 : ℝ)..u, phi x with hΦ
  have hΦd : ∀ x, HasDerivAt Φ (phi x) x := fun x =>
    integral_hasDerivAt_right (hphi.intervalIntegrable _ _)
      (hphi.stronglyMeasurableAtFilter _ _) hphi.continuousAt
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun x => (hΦd x).continuousAt
  have hip := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := 0) (b := 1)
    (u := lam) (v := Φ) (u' := lam') (v' := phi)
    (by rwa [Set.uIcc_of_le zero_le_one]) hΦc.continuousOn
    (by intro x hx; simp at hx; exact hd x ⟨hx.1, hx.2⟩)
    (by intro x _; exact hΦd x) hd' (hphi.intervalIntegrable _ _)
  rw [hip]
  have hΦ0 : Φ 0 = 0 := by simp [hΦ]
  rw [hΦ0, mul_zero, sub_zero]
  have hneg : ∫ x in (0 : ℝ)..1, lam' x * Φ x ≤ 0 := by
    have : 0 ≤ ∫ x in (0 : ℝ)..1, -(lam' x * Φ x) := by
      apply intervalIntegral.integral_nonneg zero_le_one
      intro x hx
      have := mul_nonneg (neg_nonneg.2 (hdn x hx)) (hcum x hx)
      linarith
    rw [intervalIntegral.integral_neg] at this; linarith
  have := mul_nonneg h1 (hcum 1 ⟨zero_le_one, le_refl _⟩)
  linarith

/-- Product inequality for cumulative-integral (majorization) dominance. -/
theorem majorization_product (A A' B B' dA dB' : ℝ → ℝ)
    (hA : Continuous A) (hdA : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt A (dA x) x)
    (hdAi : IntervalIntegrable dA volume 0 1) (hdAn : ∀ x ∈ Set.Icc (0 : ℝ) 1, dA x ≤ 0)
    (hA1 : 0 ≤ A 1)
    (hB' : Continuous B') (hdB : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt B' (dB' x) x)
    (hdBi : IntervalIntegrable dB' volume 0 1) (hdBn : ∀ x ∈ Set.Icc (0 : ℝ) 1, dB' x ≤ 0)
    (hB'1 : 0 ≤ B' 1)
    (hA' : Continuous A') (hB : Continuous B)
    (hAmaj : ∀ Z ∈ Set.Icc (0 : ℝ) 1, ∫ x in (0 : ℝ)..Z, A' x ≤ ∫ x in (0 : ℝ)..Z, A x)
    (hBmaj : ∀ Z ∈ Set.Icc (0 : ℝ) 1, ∫ x in (0 : ℝ)..Z, B' x ≤ ∫ x in (0 : ℝ)..Z, B x) :
    ∫ x in (0 : ℝ)..1, A' x * B' x ≤ ∫ x in (0 : ℝ)..1, A x * B x := by
  have h1 := abel_nonneg A dA (fun x => B x - B' x) hA.continuousOn hdA hdAi hdAn hA1
    (hB.sub hB') (by
      intro Z hZ
      rw [intervalIntegral.integral_sub (hB.intervalIntegrable _ _) (hB'.intervalIntegrable _ _)]
      linarith [hBmaj Z hZ])
  have h2 := abel_nonneg B' dB' (fun x => A x - A' x) hB'.continuousOn hdB hdBi hdBn hB'1
    (hA.sub hA') (by
      intro Z hZ
      rw [intervalIntegral.integral_sub (hA.intervalIntegrable _ _) (hA'.intervalIntegrable _ _)]
      linarith [hAmaj Z hZ])
  have e0 : ∫ x in (0 : ℝ)..1, (A x * B x - A' x * B' x) =
      (∫ x in (0 : ℝ)..1, A x * (B x - B' x)) + ∫ x in (0 : ℝ)..1, B' x * (A x - A' x) := by
    have i1 : IntervalIntegrable (fun x => A x * (B x - B' x)) volume 0 1 :=
      (hA.mul (hB.sub hB')).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun x => B' x * (A x - A' x)) volume 0 1 :=
      (hB'.mul (hA.sub hA')).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add i1 i2]
    congr 1; ext x; ring
  have e1 : ∫ x in (0 : ℝ)..1, (A x * B x - A' x * B' x) =
      (∫ x in (0 : ℝ)..1, A x * B x) - ∫ x in (0 : ℝ)..1, A' x * B' x :=
    intervalIntegral.integral_sub (f := fun x => A x * B x) (g := fun x => A' x * B' x)
      ((hA.mul hB).intervalIntegrable _ _) ((hA'.mul hB').intervalIntegrable _ _)
  linarith

end OfflineStochMatch.Attenuation.AbelAux

open OfflineStochMatch.Attenuation.AbelAux in
theorem solution (A A' B B' dA dB' : ℝ → ℝ)
    (hA : Continuous A) (hdA : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt A (dA x) x)
    (hdAi : IntervalIntegrable dA MeasureTheory.volume 0 1)
    (hdAn : ∀ x ∈ Set.Icc (0 : ℝ) 1, dA x ≤ 0) (hA1 : 0 ≤ A 1)
    (hB' : Continuous B') (hdB : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt B' (dB' x) x)
    (hdBi : IntervalIntegrable dB' MeasureTheory.volume 0 1)
    (hdBn : ∀ x ∈ Set.Icc (0 : ℝ) 1, dB' x ≤ 0) (hB'1 : 0 ≤ B' 1)
    (hA' : Continuous A') (hB : Continuous B)
    (hAmaj : ∀ Z ∈ Set.Icc (0 : ℝ) 1, ∫ x in (0 : ℝ)..Z, A' x ≤ ∫ x in (0 : ℝ)..Z, A x)
    (hBmaj : ∀ Z ∈ Set.Icc (0 : ℝ) 1, ∫ x in (0 : ℝ)..Z, B' x ≤ ∫ x in (0 : ℝ)..Z, B x) :
    ∫ x in (0 : ℝ)..1, A' x * B' x ≤ ∫ x in (0 : ℝ)..1, A x * B x :=
  majorization_product A A' B B' dA dB' hA hdA hdAi hdAn hA1 hB' hdB hdBi hdBn hB'1 hA' hB hAmaj hBmaj
