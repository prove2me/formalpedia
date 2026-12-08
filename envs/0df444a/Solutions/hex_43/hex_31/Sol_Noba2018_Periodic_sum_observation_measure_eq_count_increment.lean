-- Prove2me | solution 1 for Noba2018.Periodic.sum_observation_measure_eq_count_increment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:27:51.73684+00:00
-- url     : https://prove2.me/submissions/b9a8188d-e153-4ac8-9425-cccc3a5aea77

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

/-- An observation on (s,t] contributes once for each index between the counts
at s and t. Tonelli turns this pathwise index calculation into a measure
identity on predictable rectangles. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (hCount : ∀ ω n t, T n ω ≤ t ↔ n < count T t ω)
    (s t : ℝ≥0) (A : Set Ω) (hA : MeasurableSet A) :
    (∑' n, P {ω | T n ω ∈ Ioc s t ∧ ω ∈ A}) =
      ∫⁻ ω, (↑(count T t ω-count T s ω) : ℝ≥0∞) *
        A.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
  let C := fun n : ℕ => {ω | T n ω ∈ Ioc s t ∧ ω ∈ A}
  let f := fun n => (C n).indicator (fun _ : Ω => (1 : ℝ≥0∞))
  have hm (n : ℕ) : MeasurableSet (C n) :=
    ((hT.2.1 n) measurableSet_Ioc).inter hA
  calc
    (∑' n, P (C n)) = ∑' n, ∫⁻ ω, f n ω ∂P := by
      congr 1
      funext n
      exact (lintegral_indicator_one (hm n)).symm
    _ = ∫⁻ ω, ∑' n, f n ω ∂P := by
      exact (lintegral_tsum fun n => (measurable_const.indicator (hm n)).aemeasurable).symm
    _ = _ := by
      apply lintegral_congr
      intro ω
      let g := Finset.Ico (count T s ω) (count T t ω)
      have he (n : ℕ) : T n ω ∈ Ioc s t ↔ n ∈ g := by
        simp only [g, mem_Ioc, Finset.mem_Ico, ← not_le (a := T n ω) (b := s),
          hCount ω n s,hCount ω n t,not_lt]
      have hsum : (∑' n, f n ω) = ∑ n ∈ g, f n ω := by
        refine tsum_eq_sum fun n hn => ?_
        exact indicator_of_notMem (fun h => hn ((he n).1 h.1)) _
      rw [hsum]
      by_cases hw : ω ∈ A
      · have hv (n : ℕ) (hn : n ∈ g) : f n ω = 1 :=
          indicator_of_mem (show ω ∈ C n from ⟨(he n).2 hn,hw⟩) _
        rw [Finset.sum_congr rfl hv, indicator_of_mem hw, mul_one]
        simp [g, Nat.card_Ico]
      · have hv (n : ℕ) (hn : n ∈ g) : f n ω = 0 :=
          indicator_of_notMem (show ω ∉ C n from fun h => hw h.2) _
        rw [Finset.sum_congr rfl hv, indicator_of_notMem hw, mul_zero]
        simp


