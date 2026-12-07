-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.population_future_survival_from_past
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T14:17:07.553515+00:00
-- url     : https://prove2.me/submissions/004adc44-3b31-4c50-bf0e-e7ad59eb04e8

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_7a.hex_c4.Thm_Kyprianou_Ch10_Grey_population_entrance_cumulant_zero_law

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hM : HasPathMarkov Y) (hY : HasIdentifiedMechanism Y T)
    (x s t : Time) (A : Set Ω) (hA : MeasurableSet[naturalPast Y s] A)
    (hp : 0 < Y.law 1 {w | Y.process t w = 0}) :
    let v := Real.toNNReal (-Real.log (Y.law 1 {w | Y.process t w = 0}).toReal)
    Y.law x (A ∩ {w | Y.process (s+t) w ≠ 0}) =
      ∫⁻ w in A, 1 - expNegMass v (Y.process s w) ∂Y.law x := by
  let v := Real.toNNReal (-Real.log (Y.law 1 {w | Y.process t w = 0}).toReal)
  let P := Y.law x
  let B : Set Mass := {0}
  have hB : MeasurableSet B := measurableSet_singleton _
  have hK (z : Mass) : extendedTransition Y t z B = expNegMass v z := by
    by_cases hz : z = ⊤
    · simp [extendedTransition,hz,B,expNegMass,Measure.dirac_apply']
    · rw [show extendedTransition Y t z = transition Y t z.toNNReal by simp [extendedTransition,hz],
        transition,Measure.map_apply (Y.measurable_coordinate t) hB]
      change Y.law z.toNNReal {w | Y.process t w = 0} = _
      rw [Kyprianou.Ch10.Grey.population_entrance_cumulant_zero_law Y T hY t hp z.toNNReal]
      simp only [expNegMass,hz,if_false]
      rfl
  have hU (z : Mass) : extendedTransition Y t z Set.univ = 1 := by
    by_cases hz : z = ⊤
    · simp [extendedTransition,hz]
    · letI := Y.probability z.toNNReal
      rw [show extendedTransition Y t z = transition Y t z.toNNReal by simp [extendedTransition,hz],
        transition,Measure.map_apply (Y.measurable_coordinate t) MeasurableSet.univ]
      simp
  have hNot (z : Mass) : extendedTransition Y t z Bᶜ = 1 - expNegMass v z := by
    rw [measure_compl hB (ne_top_of_le_ne_top ENNReal.one_ne_top (hU z ▸ measure_mono (subset_univ B))),
      hU,hK]
  have H := hM s t x A Bᶜ hA hB.compl
  change P (A ∩ {w | Y.process (s+t) w ≠ 0}) =
    ∫⁻ w in A, extendedTransition Y t (Y.process s w) Bᶜ ∂P at H
  simpa only [hNot] using H
