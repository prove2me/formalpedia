-- Prove2me | solution 1 for Noba2021.Bridges.cashHorizonNegativeNull
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:05:27.217292+00:00
-- url     : https://prove2.me/submissions/a65e107c-c48f-42f9-ac7c-eefe355ce997

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (A : ℝ≥0 → ℝ) (hm : Monotone A) (h0 : 0 ≤ A 0)
    (hr : ∀ t, ContinuousWithinAt A (Ici t) t) (T : ℝ) :
    (pathMeasure A).restrict (Iic T) = (pathMeasure A).restrict (Icc 0 T) := by
  obtain ⟨B,hB0,hBA,hμ⟩ := Noba2021.Bridges.policyRegulatorStieltjes A hm h0 hr
  have hn : pathMeasure A (Iio 0) = 0 := by
    rw [← hμ]
    exact (Noba2021.Bridges.atomStieltjesBridge B hB0).2
  have hsub : Icc (0:ℝ) T ⊆ Iic T := fun _ h => h.2
  have hnull : pathMeasure A (Iic T \ Icc 0 T) = 0 :=
    measure_mono_null (fun x hx => lt_of_not_ge (fun hx0 => hx.2 ⟨hx0,hx.1⟩)) hn
  have hme : MeasurableSet (Icc (0:ℝ) T) := measurableSet_Icc
  have h := Measure.restrict_inter_add_sdiff (μ := pathMeasure A) (Iic T) hme
  rw [inter_eq_right.mpr hsub, Measure.restrict_eq_zero.mpr hnull, add_zero] at h
  exact h.symm
