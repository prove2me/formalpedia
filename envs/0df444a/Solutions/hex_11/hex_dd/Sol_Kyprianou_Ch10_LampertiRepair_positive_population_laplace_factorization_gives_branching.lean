-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.positive_population_laplace_factorization_gives_branching
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:23:18.190954+00:00
-- url     : https://prove2.me/submissions/cfb2cc67-b943-4fab-810b-769baaa80db8

import Theorems.hex_e0.hex_cf.Thm_Kyprianou_Ch10_Grey_population_laplace_determines_law
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hMult : ∀ (t q x y : Time), 0 < q →
      laplace Y (x + y) t q = laplace Y x t q * laplace Y y t q) :
    HasBranching Y := by
  intro t x y
  letI : IsProbabilityMeasure (Y.law x) := Y.probability x
  letI : IsProbabilityMeasure (Y.law y) := Y.probability y
  letI : IsProbabilityMeasure (Y.law (x+y)) := Y.probability (x+y)
  let Z (z : Ω × Ω) := Y.process t z.1 + Y.process t z.2
  have hm := Y.measurable_coordinate t
  have hZ : Measurable Z := (hm.comp measurable_fst).add (hm.comp measurable_snd)
  let P' : ProbabilityMeasure Mass := ⟨transition Y t (x+y),Measure.isProbabilityMeasure_map hm.aemeasurable⟩
  let Q' : ProbabilityMeasure Mass := ⟨((Y.law x).prod (Y.law y)).map Z,
    Measure.isProbabilityMeasure_map hZ.aemeasurable⟩
  have hK (θ : Time) : Measurable (expNegMass θ) := by
    have H := ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp ((ENNReal.measurable_toReal.const_mul (θ : ℝ)).neg))
    exact measurable_const.piecewise (measurableSet_singleton (⊤ : Mass)) H
  have hAdd (θ : Time) (a b : Mass) :
      expNegMass θ (a+b) = expNegMass θ a * expNegMass θ b := by
    by_cases ha : a = ⊤
    · simp [ha,expNegMass]
    by_cases hb : b = ⊤
    · simp [hb,expNegMass]
    rw [expNegMass,if_neg (ENNReal.add_ne_top.mpr ⟨ha,hb⟩),
      expNegMass,if_neg ha,expNegMass,if_neg hb,ENNReal.toReal_add ha hb,
      mul_add,neg_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have he := Kyprianou.Ch10.Grey.population_laplace_determines_law P' Q' (by
    intro n hn
    let q : Time := n
    have hq : 0 < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    change (∫⁻ z, expNegMass q z ∂(Y.law (x+y)).map (Y.process t)) =
      ∫⁻ z, expNegMass q z ∂((Y.law x).prod (Y.law y)).map Z
    rw [lintegral_map (hK q) hm,lintegral_map (hK q) hZ]
    change laplace Y (x+y) t q = ∫⁻ z : Ω × Ω,
      expNegMass q (Y.process t z.1 + Y.process t z.2) ∂(Y.law x).prod (Y.law y)
    rw [hMult t q x y hq]
    simp only [hAdd]
    exact (lintegral_prod_mul ((hK q).comp hm).aemeasurable
      ((hK q).comp hm).aemeasurable).symm)
  exact congrArg ((↑) : ProbabilityMeasure Mass → Measure Mass) he
