-- Prove2me | solution 1 for XerothNullConeClock.capped_clock_from_focusing
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T23:29:10.66724+00:00
-- url     : https://prove2.me/submissions/294fe3b8-a128-4e97-962c-7462bfb8ef2b

import Mathlib

open Set MeasureTheory

theorem solution (a b ρ : ℝ) (hab : a ≤ b) (hρ : 0 < ρ) (p Q u : ℝ → ℝ)
    (hp : ∀ v ∈ Icc a b, 0 < p v)
    (hQ : ContinuousOn Q (Icc a b)) (hQ₀ : ∀ v ∈ Icc a b, 0 ≤ Q v)
    (hd : ∀ v ∈ Icc a b, HasDerivAt (fun w => Real.log (p w)) (-Q v) v)
    (hu : ∀ v ∈ Icc a b, HasDerivAt u (ρ / p v) v) :
    p a * (u b - u a) = ρ * (∫ v in a..b, Real.exp (∫ w in a..v, Q w)) ∧
    ρ * (b - a) ≤ p a * (u b - u a) := by
  have pre (v : ℝ) (hv : v ∈ Icc a b) : p v = p a * Real.exp (-(∫ w in a..v, Q w)) := by
    have sub : Icc a v ⊆ Icc a b := Icc_subset_Icc_right hv.2
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun w => Real.log (p w)) (f' := fun w => -Q w)
      (fun w hw => hd w (sub (by rwa [uIcc_of_le hv.1] at hw)))
      ((hQ.mono sub).neg.intervalIntegrable_of_Icc hv.1)
    rw [intervalIntegral.integral_neg] at h
    rw [← Real.exp_log (hp v hv),
      show Real.log (p v) = Real.log (p a) + -(∫ w in a..v, Q w) by linarith,
      Real.exp_add, Real.exp_log (hp a (left_mem_Icc.mpr hab))]
  have hpa := hp a (left_mem_Icc.mpr hab)
  have hi : IntervalIntegrable Q volume a b := hQ.intervalIntegrable_of_Icc hab
  have hc : ContinuousOn (fun v => Real.exp (∫ w in a..v, Q w)) (Icc a b) :=
    Real.continuous_exp.comp_continuousOn (by simpa [uIcc_of_le hab] using (intervalIntegral.continuousOn_primitive_interval' hi (left_mem_uIcc : a ∈ uIcc a b)))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun v => p a * u v) (f' := fun v => ρ * Real.exp (∫ w in a..v, Q w))
    (fun v hv => by
      rw [uIcc_of_le hab] at hv
      have he : ρ * Real.exp (∫ w in a..v, Q w) = p a * (ρ / p v) := by
        rw [pre v hv, Real.exp_neg]
        field_simp [hpa.ne', Real.exp_ne_zero]
      rw [he]
      exact (hu v hv).const_mul (p a))
    ((hc.const_mul ρ).intervalIntegrable_of_Icc hab)
  rw [intervalIntegral.integral_const_mul] at h
  have heq : p a * (u b - u a) = ρ * (∫ v in a..b, Real.exp (∫ w in a..v, Q w)) := by linarith
  refine ⟨heq, ?_⟩
  rw [heq]
  apply mul_le_mul_of_nonneg_left _ hρ.le
  have hbnd : (∫ _v in a..b, (1:ℝ)) ≤ ∫ v in a..b, Real.exp (∫ w in a..v, Q w) := intervalIntegral.integral_mono_on hab
    (f := fun _ : ℝ => (1:ℝ)) (g := fun v => Real.exp (∫ w in a..v, Q w))
    intervalIntegrable_const (hc.intervalIntegrable_of_Icc hab)
    (fun v hv => Real.one_le_exp (intervalIntegral.integral_nonneg hv.1
      (fun w hw => hQ₀ w ⟨hw.1, hw.2.trans hv.2⟩)))
  simpa using hbnd
