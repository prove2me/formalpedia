-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.critical_small_population_marginal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T20:47:36.868113+00:00
-- url     : https://prove2.me/submissions/acf3bab3-a555-45c8-a738-550a1060cdc3

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_5a.hex_3a.Thm_Kyprianou_Ch10_Grey_population_natural_past
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (IsPopulationConditioning populationDensity)
set_option autoImplicit false

theorem solution
    {Ω : Type*} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω) (x t : Time)
    (C : Conditioning.CandidateLaw Ω) (hC : IsPopulationConditioning Y 0 x C)
    (hx : 0 < x) (ht : 0 < t) (ε : ℝ) (hε : 0 ≤ ε) :
    C.tilted {w | Y.process t w ≤ ENNReal.ofReal ε} ≤
      ENNReal.ofReal (ε/(x : ℝ)) := by
  letI := Y.probability x
  let A := {w | Y.process t w ≤ ENNReal.ofReal ε}
  have hcoord := (Kyprianou.Ch10.Grey.population_natural_past Y).2.2 t t le_rfl
  have ha : @MeasurableSet Ω (naturalPast Y t) A :=
    hcoord measurableSet_Iic
  have hAf : @MeasurableSet Ω (C.filtration t) A := by rw [hC.2.1 t]; exact ha
  rw [hC.2.2 t A ht hAf]
  have hm : MeasurableSet A := Y.measurable_coordinate t measurableSet_Iic
  have hfix : ∀ᵐ w ∂(Y.law x).restrict A, Y.process t w ≤ ENNReal.ofReal ε :=
    ae_restrict_mem hm
  calc
    _ ≤ ∫⁻ _ in A, ENNReal.ofReal (ε/(x : ℝ)) ∂Y.law x := by
      apply lintegral_mono_ae
      filter_upwards [hfix] with w hw
      have hR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hw
      rw [ENNReal.toReal_ofReal hε] at hR
      simp only [populationDensity, zero_mul, Real.exp_zero, one_mul]
      apply ENNReal.ofReal_le_ofReal
      exact div_le_div_of_nonneg_right hR x.coe_nonneg
    _ ≤ _ := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      calc
        _ ≤ ENNReal.ofReal (ε/(x : ℝ)) * 1 := by
          gcongr
          exact prob_le_one (μ := Y.law x)
        _ = _ := mul_one _
