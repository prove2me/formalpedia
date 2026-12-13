-- Prove2me | solution 1 for RefractedLevy2010.Bridges.fullDensityMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:34:02.590332+00:00
-- url     : https://prove2.me/submissions/a2ccf8fb-dab3-47b2-ae70-2de7e55671fe

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set RefractedLevy2010

private theorem scaleMeasurable (f : ℝ → ℝ) (h0 : ∀ x < 0, f x = 0)
    (hc : ContinuousOn f (Ici 0)) : Measurable f := by
  have ht : Continuous (fun x : ℝ => f (max 0 x)) :=
    hc.comp_continuous (continuous_const.max continuous_id) (fun x => mem_Ici.mpr (le_max_left _ x))
  have he : f = fun x => if 0 ≤ x then f (max 0 x) else 0 := by
    funext x
    by_cases hx : 0 ≤ x
    · simp [hx,max_eq_right hx]
    · simp [hx,h0 x (lt_of_not_ge hx)]
  rw [he]
  exact ht.measurable.ite measurableSet_Ici measurable_const

theorem solution (W V : ℝ → ℝ) (δ b p r x : ℝ)
    (hW0 : ∀ y < 0, W y = 0) (hWc : ContinuousOn W (Ici 0))
    (hV0 : ∀ y < 0, V y = 0) (hVc : ContinuousOn V (Ici 0)) :
    Measurable (fullDensity W V δ b p r x) := by
  have hW := scaleMeasurable W hW0 hWc
  have hV := scaleMeasurable V hV0 hVc
  have hD : Measurable (fun e : ℝ × ℝ => deriv W (e.2-e.1)) :=
    (measurable_deriv W).comp (measurable_snd.sub measurable_fst)
  have hV' : Measurable (fun y : ℝ => V (x-y)) := hV.comp (measurable_const.sub measurable_id)
  have hA : Measurable (fun y : ℝ => ∫ z in b..x, V (x-z)*deriv W (z-y)) := by
    have hF : Measurable (fun e : ℝ × ℝ => V (x-e.2)*deriv W (e.2-e.1)) :=
      (hV'.comp measurable_snd).mul hD
    by_cases he : b ≤ x
    · simp only [intervalIntegral.integral_of_le he]
      exact hF.stronglyMeasurable.integral_prod_right'.measurable
    · simp only [intervalIntegral.integral_of_ge (le_of_not_ge he)]
      exact hF.stronglyMeasurable.integral_prod_right'.measurable.neg
  have hw : Measurable (fun y => w W V δ b x y) :=
    (hW.comp (measurable_const.sub measurable_id)).add (measurable_const.mul hA)
  have hk : Measurable (kernel W V δ b x) :=
    hV'.ite measurableSet_Ici hw
  have ht : Measurable (fun y => tailLaplace (fun z => deriv W (z-y)) r b) := by
    have hF : Measurable (fun e : ℝ × ℝ => Real.exp (-r*e.2)*deriv W (e.2-e.1)) :=
      (measurable_const.mul measurable_snd).exp.mul hD
    exact hF.stronglyMeasurable.integral_prod_right'.measurable
  have hc : Measurable (fun y : ℝ => if b ≤ y then Real.exp (-r*(y-b))/δ
      else Real.exp (r*b)*tailLaplace (fun z => deriv W (z-y)) r b) :=
    ((measurable_const.mul (measurable_id.sub measurable_const)).exp.div_const δ).ite
      measurableSet_Ici (measurable_const.mul ht)
  exact (measurable_const.mul hc).sub hk
