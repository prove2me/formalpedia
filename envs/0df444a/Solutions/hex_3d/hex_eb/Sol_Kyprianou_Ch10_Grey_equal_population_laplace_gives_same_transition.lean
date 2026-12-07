-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.equal_population_laplace_gives_same_transition
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T00:21:26.63584+00:00
-- url     : https://prove2.me/submissions/609c7d59-8a46-4f2f-aac7-5340db620d6e

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_e0.hex_cf.Thm_Kyprianou_Ch10_Grey_population_laplace_determines_law
import Theorems.hex_e0.hex_57.Thm_Kyprianou_Ch10_Grey_positive_laplace_kernel_continuous
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

set_option autoImplicit false
open MeasureTheory Kyprianou.Ch10
open scoped NNReal ENNReal

theorem solution {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (Y : CSBPRaw Ω₁) (Z : CSBPRaw Ω₂)
    (h : ∀ x t q : Time, laplace Y x t q = laplace Z x t q) (t : Time) :
    extendedTransition Y t = extendedTransition Z t := by
  funext z
  by_cases hz : z = ⊤
  · simp [extendedTransition,hz]
  rw [extendedTransition,extendedTransition,if_neg hz,if_neg hz]
  let x := z.toNNReal
  letI := Y.probability x
  letI := Z.probability x
  let P : ProbabilityMeasure Mass :=
    ⟨transition Y t x, Measure.isProbabilityMeasure_map (Y.measurable_coordinate t).aemeasurable⟩
  let Q : ProbabilityMeasure Mass :=
    ⟨transition Z t x, Measure.isProbabilityMeasure_map (Z.measurable_coordinate t).aemeasurable⟩
  change (P : Measure Mass) = (Q : Measure Mass)
  refine congrArg (fun S : ProbabilityMeasure Mass => (S : Measure Mass)) ?_
  apply Kyprianou.Ch10.Grey.population_laplace_determines_law
  intro n hn
  have hp : 0 < (n : Time) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hm := (Kyprianou.Ch10.Grey.positive_laplace_kernel_continuous _ hp).1.measurable
  change (∫⁻ v, expNegMass (n : Time) v ∂(Y.law x).map (Y.process t)) =
      ∫⁻ v, expNegMass (n : Time) v ∂(Z.law x).map (Z.process t)
  rw [lintegral_map hm (Y.measurable_coordinate t),lintegral_map hm (Z.measurable_coordinate t)]
  exact h x t n
