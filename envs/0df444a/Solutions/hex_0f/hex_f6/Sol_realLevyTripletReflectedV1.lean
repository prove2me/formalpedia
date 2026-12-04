-- Prove2me | solution 1 for realLevyTripletReflectedV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:55:14.027641+00:00
-- url     : https://prove2.me/submissions/783396c0-278b-47bd-a1da-851188d4a6eb

import Mathlib
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {W : Type} [MeasurableSpace W] (P : Measure W)
    (X : NNReal → W → Real) (b : Real) (s : NNReal) (nu : Measure Real)
    (h : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b s nu) :
    Kyprianou.Ch06.IsLevyKhintchineTriplet P (fun t w => -X t w) (-b) s
      (nu.map fun z : Real => -z) ∧
    ∀ a : Real, (nu.map fun z : Real => -z) (Iio (-a)) = nu (Ioi a) := by
  have hn : Measurable (fun z : Real => -z) := continuous_neg.measurable
  have hpre (a : Real) : (fun z : Real => -z) ⁻¹' Iio (-a) = Ioi a := by ext z; simp
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · rw [Measure.map_apply hn (measurableSet_singleton (0:Real))]
    simpa using h.1
  · have hm : Measurable (fun z : Real => ENNReal.ofReal (min 1 (z^2))) := by fun_prop
    rw [lintegral_map hm hn]
    simpa using h.2.1
  · let J (theta z : Real) :=
      Complex.exp (Complex.I * (↑(theta*z) : Complex)) - 1 -
        if |z| < 1 then Complex.I * (↑(theta*z) : Complex) else 0
    have hj (theta : Real) : Measurable (J theta) := by
      dsimp [J]
      apply Measurable.sub (by fun_prop)
      exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
        (by fun_prop) measurable_const
    have hev (theta z : Real) : J theta (-z) = J (-theta) z := by
      simp only [J,abs_neg,mul_neg,neg_mul]
    intro theta
    apply (integrable_map_measure (hj theta).aestronglyMeasurable hn.aemeasurable).mpr
    change Integrable (fun z : Real => J theta (-z)) nu
    simp only [hev]
    exact h.2.2.1 (-theta)
  · let J (theta z : Real) :=
      Complex.exp (Complex.I * (↑(theta*z) : Complex)) - 1 -
        if |z| < 1 then Complex.I * (↑(theta*z) : Complex) else 0
    have hj (theta : Real) : Measurable (J theta) := by
      dsimp [J]
      apply Measurable.sub (by fun_prop)
      exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
        (by fun_prop) measurable_const
    intro t theta
    have hi := integral_map (μ := nu) hn.aemeasurable (hj theta).aestronglyMeasurable
    have hev (z : Real) : J theta (-z) = J (-theta) z := by
      simp only [J,abs_neg,mul_neg,neg_mul]
    rw [show (∫ z : Real, Complex.exp (Complex.I * (↑(theta*z) : Complex)) - 1 -
        (if |z| < 1 then Complex.I * (↑(theta*z) : Complex) else 0) ∂(nu.map fun z : Real => -z)) =
        ∫ z : Real, J (-theta) z ∂nu by simpa only [hev] using hi]
    simpa only [J,mul_neg,neg_mul,neg_sq] using h.2.2.2 t (-theta)
  · intro a
    rw [Measure.map_apply hn measurableSet_Iio,hpre]

