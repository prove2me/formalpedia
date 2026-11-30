-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.positiveMixturePackage
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:30:04.689979+00:00
-- url     : https://prove2.me/submissions/9f03e2c4-7416-4edb-895d-7955b79099b3

import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Construct a finite positive mixture of a zero atom and two atomless nonnegative measures, recording its support, mass, tail and Laplace transform. -/
theorem solution
    (E K : Measure ℝ) [IsFiniteMeasure E] [IsFiniteMeasure K]
    (m c r : ℝ) (hm : 0 ≤ m) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hE : E (Iio 0) = 0) (hK : K (Iio 0) = 0)
    (he : ∀ u : ℝ, E {u} = 0) (hk : ∀ u : ℝ, K {u} = 0) :
    ∃ B : FiniteMeasure ℝ,
      (B : Measure ℝ) (Iio 0) = 0 ∧
      (B : Measure ℝ) {0} = ENNReal.ofReal m ∧
      (∀ u : ℝ, u ≠ 0 → (B : Measure ℝ) {u} = 0) ∧
      (B : Measure ℝ) univ = ENNReal.ofReal m +
        ENNReal.ofReal c * E univ + ENNReal.ofReal r * K univ ∧
      (∀ u : ℝ, 0 ≤ u → (B : Measure ℝ) (Ioi u) =
        ENNReal.ofReal c * E (Ioi u) + ENNReal.ofReal r * K (Ioi u)) ∧
      (∀ b : ℝ, (∫⁻ z, ENNReal.ofReal (Real.exp (-b*z)) ∂(B : Measure ℝ)) =
        ENNReal.ofReal m +
          ENNReal.ofReal c * (∫⁻ z, ENNReal.ofReal (Real.exp (-b*z)) ∂E) +
          ENNReal.ofReal r * (∫⁻ z, ENNReal.ofReal (Real.exp (-b*z)) ∂K)) := by
  let M : Measure ℝ := ENNReal.ofReal m • Measure.dirac 0 +
    ENNReal.ofReal c • E + ENNReal.ofReal r • K
  haveI : IsFiniteMeasure (ENNReal.ofReal m • Measure.dirac (0 : ℝ)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  haveI : IsFiniteMeasure (ENNReal.ofReal c • E) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  haveI : IsFiniteMeasure (ENNReal.ofReal r • K) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  let B : FiniteMeasure ℝ := ⟨M, by dsimp [M]; infer_instance⟩
  have happly (S : Set ℝ) : (B : Measure ℝ) S =
      ENNReal.ofReal m * Measure.dirac (0 : ℝ) S +
      ENNReal.ofReal c * E S + ENNReal.ofReal r * K S := by
    change M S = _
    simp [M, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  refine ⟨B,?_,?_,?_,?_,?_,?_⟩
  · rw [happly,hE,hK,Measure.dirac_apply' _ measurableSet_Iio]
    simp
  · rw [happly,he,hk,Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  · intro u hu
    rw [happly,he,hk,Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp [Ne.symm hu]
  · rw [happly]
    simp
  · intro u hu
    rw [happly,Measure.dirac_apply' _ measurableSet_Ioi]
    simp [not_lt.mpr hu]
  · intro b
    change (∫⁻ z, ENNReal.ofReal (Real.exp (-b*z)) ∂M) = _
    simp [M, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
