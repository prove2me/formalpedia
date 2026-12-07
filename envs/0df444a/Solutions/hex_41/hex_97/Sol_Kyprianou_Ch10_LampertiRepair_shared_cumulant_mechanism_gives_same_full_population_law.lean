-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.shared_cumulant_mechanism_gives_same_full_population_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T14:20:59.201047+00:00
-- url     : https://prove2.me/submissions/1aacd77a-4d60-4c23-98cf-803378c3648c

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_e0.hex_cf.Thm_Kyprianou_Ch10_Grey_population_laplace_determines_law
import Theorems.hex_41.hex_a2.Thm_Kyprianou_Ch10_Grey_same_branching_mechanism_has_same_laplace_marginals
import Theorems.hex_6e.hex_6d.Thm_Kyprianou_Ch10_Grey_equal_markov_transitions_give_same_population_path_law
import Theorems.hex_e0.hex_57.Thm_Kyprianou_Ch10_Grey_positive_laplace_kernel_continuous
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

set_option autoImplicit false
open MeasureTheory Kyprianou.Ch10
open scoped NNReal ENNReal

theorem solution {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D]
    (Y : CSBPRaw Ω) (Z : CSBPRaw D) (T : Mechanism.Parameters)
    (hBY : HasBranching Y) (hBZ : HasBranching Z)
    (hMY : HasPathMarkov Y) (hMZ : HasPathMarkov Z)
    (hTY : HasIdentifiedMechanism Y T) (hTZ : HasIdentifiedMechanism Z T)
    (x : Time) :
    (Y.law x).map (fun w t => Y.process t w) = (Z.law x).map (fun w t => Z.process t w) := by
  obtain ⟨u,hu,hYu⟩ := hTY
  obtain ⟨v,hv,hZv⟩ := hTZ
  have E (t : Time) : extendedTransition Y t = extendedTransition Z t := by
    funext a
    by_cases ha : a = ⊤
    · simp [ha,extendedTransition_top]
    · lift a to ℝ≥0 using ha with r
      rw [extendedTransition_finite,extendedTransition_finite]
      letI := Y.probability r
      letI := Z.probability r
      let p : ProbabilityMeasure Mass :=
        ⟨transition Y t r, Measure.isProbabilityMeasure_map (Y.measurable_coordinate t).aemeasurable⟩
      let q : ProbabilityMeasure Mass :=
        ⟨transition Z t r, Measure.isProbabilityMeasure_map (Z.measurable_coordinate t).aemeasurable⟩
      have h := Kyprianou.Ch10.Grey.population_laplace_determines_law p q ?_
      · exact congrArg (fun a : ProbabilityMeasure Mass => (a : Measure Mass)) h
      · intro n hn
        have hK := (Kyprianou.Ch10.Grey.positive_laplace_kernel_continuous
          (n : Time) (by exact_mod_cast Nat.pos_of_ne_zero hn)).1.measurable
        change (∫⁻ z, expNegMass (n : Time) z ∂(Y.law r).map (Y.process t)) =
          ∫⁻ z, expNegMass (n : Time) z ∂(Z.law r).map (Z.process t)
        rw [lintegral_map hK (Y.measurable_coordinate t),lintegral_map hK (Z.measurable_coordinate t)]
        exact Kyprianou.Ch10.Grey.same_branching_mechanism_has_same_laplace_marginals
          Y Z T u v hu hv hYu hZv r t n
  exact Kyprianou.Ch10.Grey.equal_markov_transitions_give_same_population_path_law
    Y Z hBY hBZ hMY hMZ E x
