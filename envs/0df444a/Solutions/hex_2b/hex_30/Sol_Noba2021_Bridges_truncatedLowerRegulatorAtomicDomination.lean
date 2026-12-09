-- Prove2me | solution 1 for Noba2021.Bridges.truncatedLowerRegulatorAtomicDomination
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:40:30.300858+00:00
-- url     : https://prove2.me/submissions/1eb55297-2d8e-40a5-a054-fe7b31641647

import Theorems.hex_a6.hex_26.Thm_Noba2021_Bridges_finiteMeasureDominatedByIoc
import Theorems.hex_ab.hex_4d.Thm_Noba2021_Bridges_stieltjesDominationRemoveSingularCharge
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (R L D : Measure ℝ) (T : ℝ) (hT : 0 ≤ T)
    [IsFiniteMeasure (R.restrict (Ioc 0 T))] [IsFiniteMeasure (L.restrict (Ioc 0 T))]
    [IsFiniteMeasure D]
    (hSing : R ⟂ₘ L)
    (h : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → R (Ioc s t) ≤ D (Ioc s t)+L (Ioc s t)) :
    R.restrict (Ioc 0 T) ≤ D := by
  let r := R.restrict (Ioc 0 T)
  let l := L.restrict (Ioc 0 T)
  let d := D.restrict (Ioc 0 T)
  have hi : IsFiniteMeasure (d+l) := inferInstance
  have H (s t : ℝ) (hst : s ≤ t) : r (Ioc s t) ≤ (d+l) (Ioc s t) := by
    unfold r d l
    rw [Measure.add_apply,Measure.restrict_apply measurableSet_Ioc,
      Measure.restrict_apply measurableSet_Ioc,Measure.restrict_apply measurableSet_Ioc]
    have he : Ioc s t∩Ioc 0 T=Ioc (max s 0) (min t T) := by
      ext z
      simp only [mem_inter_iff,mem_Ioc,max_lt_iff,le_min_iff]
      tauto
    rw [he]
    by_cases hst' : max s 0 ≤ min t T
    · exact h _ _ (le_max_right ..) hst' (min_le_right ..)
    · rw [Ioc_eq_empty (fun h => hst' h.le),measure_empty,measure_empty,measure_empty,add_zero]
  have hD := Noba2021.Bridges.finiteMeasureDominatedByIoc r (d+l) H
  have hS : r ⟂ₘ l := hSing.mono Measure.restrict_le_self Measure.restrict_le_self
  exact (Noba2021.Bridges.stieltjesDominationRemoveSingularCharge r l d hD hS).trans Measure.restrict_le_self
