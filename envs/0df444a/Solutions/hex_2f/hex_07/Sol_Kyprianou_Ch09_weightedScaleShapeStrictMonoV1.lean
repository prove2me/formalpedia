-- Prove2me | solution 1 for Kyprianou.Ch09.weightedScaleShapeStrictMonoV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:42:59.738647+00:00
-- url     : https://prove2.me/submissions/5b6e2fc2-c640-4aa0-aa58-7bbb9c3c361d

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set
open scoped Topology
set_option autoImplicit false

theorem solution (p : ℝ) (W : ℝ → ℝ) (hp : 0 < p)
    (hneg : ∀ y < 0, W y = 0)
    (hc : ContinuousOn W (Ici 0))
    (hi : IntegrableOn (fun y : ℝ => Real.exp (-y) * W y) (Ioi 0))
    (hmass : (∫ y in Ioi (0 : ℝ), Real.exp (-y) * W y) = p⁻¹)
    (htail : ∀ t > 0, Real.exp (-t) * W t <
      ∫ y in Ioi t, Real.exp (-y) * W y) :
    StrictMono (fun t : ℝ => Real.exp t *
      (1 - p * ∫ y in (0 : ℝ)..t, Real.exp (-y) * W y)) := by
  let f := fun y : ℝ => Real.exp (-y) * W y
  let A := fun t : ℝ => Real.exp t * (1 - p * ∫ y in (0 : ℝ)..t, f y)
  have hfc : ContinuousOn f (Ici 0) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn.mul hc
  have hall : Integrable f := by
    have hnegint : IntegrableOn f (Iio (0 : ℝ)) := by
      apply (integrableOn_congr_fun (f := f) (g := fun _ => (0 : ℝ)) ?_ measurableSet_Iio).mpr
      · exact integrable_zero _ _ _
      · intro y hy
        dsimp [f]
        rw [hneg y hy, mul_zero]
    have hi' : IntegrableOn f (Ici (0 : ℝ)) := by
      simpa only [IntegrableOn, restrict_Ioi_eq_restrict_Ici] using hi
    have hu : Iio (0 : ℝ) ∪ Ici 0 = univ := by
      simp
    simpa only [hu, integrableOn_univ] using hnegint.union hi'
  have hA : Continuous A := by
    exact Real.continuous_exp.mul (continuous_const.sub
      (continuous_const.mul (intervalIntegral.continuous_primitive (fun a b => hall.intervalIntegrable) 0)))
  have hleft : ∀ t ≤ 0, A t = Real.exp t := by
    intro t ht
    have hz : (∫ y in (0 : ℝ)..t, f y) = 0 := by
      rw [intervalIntegral.integral_of_ge ht]
      have hset : (∫ y in Ioc t (0 : ℝ), f y) = 0 := by
        rw [integral_Ioc_eq_integral_Ioo]
        have he : (∫ y in Ioo t (0 : ℝ), f y) =
            ∫ y in Ioo t (0 : ℝ), (0 : ℝ) := by
          apply setIntegral_congr_fun measurableSet_Ioo
          intro y hy
          dsimp [f]
          rw [hneg y hy.2, mul_zero]
        simpa using he
      rw [hset, neg_zero]
    simp [A, hz]
  have hr : StrictMonoOn A (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) hA.continuousOn
    intro t ht
    rw [interior_Ici] at ht
    have ht' : 0 < t := ht
    have hct : ContinuousAt f t :=
      (hfc t ht'.le).continuousAt (Ici_mem_nhds ht')
    have hder := intervalIntegral.integral_hasDerivAt_right
      (hall.intervalIntegrable (a := 0) (b := t))
      hall.aestronglyMeasurable.stronglyMeasurableAtFilter hct
    have hD := (Real.hasDerivAt_exp t).mul
      ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_const t p).mul hder))
    have hD' : HasDerivAt A
        (Real.exp t * (1 - p * (∫ y in (0 : ℝ)..t, f y) - p * f t)) t := by
      convert hD using 1 <;> first | rfl | (
        change Real.exp t * (1 - p * (∫ y in (0 : ℝ)..t, f y) - p * f t) =
          Real.exp t * (1 - p * (∫ y in (0 : ℝ)..t, f y)) +
          Real.exp t * (0 - (0 * (∫ y in (0 : ℝ)..t, f y) + p * f t))
        ring)
    rw [hD'.deriv]
    have hunion : Ioc (0 : ℝ) t ∪ Ioi t = Ioi 0 := Ioc_union_Ioi_eq_Ioi ht'.le
    have hdisj : Disjoint (Ioc (0 : ℝ) t) (Ioi t) := by
      rw [Set.disjoint_left]
      exact fun _ h1 h2 => (not_lt_of_ge h1.2) h2
    have hsplit :
        (∫ y in (0 : ℝ)..t, f y) + (∫ y in Ioi t, f y) = p⁻¹ := by
      rw [intervalIntegral.integral_of_le ht'.le, ← setIntegral_union hdisj
        measurableSet_Ioi hall.integrableOn hall.integrableOn, hunion]
      exact hmass
    have he : 1 - p * (∫ y in (0 : ℝ)..t, f y) - p * f t =
        p * ((∫ y in Ioi t, f y) - f t) := by
      have hp1 : p * p⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
      linear_combination -p * hsplit - hp1
    rw [he]
    exact mul_pos (Real.exp_pos _) (mul_pos hp (sub_pos.mpr (htail t ht')))
  change StrictMono A
  intro x y hxy
  by_cases hy : y ≤ 0
  · rw [hleft x (hxy.le.trans hy), hleft y hy]
    exact Real.exp_lt_exp.mpr hxy
  by_cases hx : 0 ≤ x
  · exact hr hx (le_of_not_ge hy) hxy
  · calc
      A x = Real.exp x := hleft x (le_of_not_ge hx)
      _ < Real.exp 0 := Real.exp_lt_exp.mpr (lt_of_not_ge hx)
      _ = A 0 := (hleft 0 le_rfl).symm
      _ < A y := hr (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (le_of_not_ge hy) (lt_of_not_ge hy)
