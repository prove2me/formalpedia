-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.conditioned_reciprocal_moment_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T14:22:29.858551+00:00
-- url     : https://prove2.me/submissions/5a96174b-7ea0-4a78-9fd0-2a0d866dcc02

import Theorems.hex_45.hex_05.Thm_Kyprianou_Ch10_Bridges_levy_conditioned_test_integral
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp

open MeasureTheory Set Filter Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning)
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (x t : Time) (hx : 0 < x) (ht : 0 < t)
    (C : Conditioning.CandidateLaw Ω) (hC : IsLevyConditioning X x C) :
    (∫⁻ w, Clock.positiveReciprocal (X.path t w) ∂C.tilted) ≤ ENNReal.ofReal ((x : ℝ)⁻¹) := by
  letI : IsProbabilityMeasure (X.law (x : ℝ)) := X.probability x
  have hm : Measurable Clock.positiveReciprocal := by
    exact Measurable.ite measurableSet_Ioi (ENNReal.measurable_ofReal.comp measurable_inv) measurable_const
  rw [Kyprianou.Ch10.Bridges.levy_conditioned_test_integral X hX x t ht C hC Clock.positiveReciprocal hm]
  calc
    _ ≤ ∫⁻ _ : Ω, ENNReal.ofReal ((x : ℝ)⁻¹) ∂X.law (x : ℝ) := by
      apply lintegral_mono
      intro w
      by_cases h : (t : Mass) < Levy.firstStrictNegative X.path w
      · let z := X.path t w
        simp only [if_pos h]
        change ENNReal.ofReal (z/(x : ℝ)) * Clock.positiveReciprocal z ≤ _
        by_cases hz : 0 < z
        · rw [Clock.positiveReciprocal,if_pos hz,
            ← ENNReal.ofReal_mul (div_nonneg hz.le x.coe_nonneg)]
          congr 1
          field_simp [hz.ne'] <;> rfl
        · have hz' : z / (x : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hz) x.coe_nonneg
          simp [Clock.positiveReciprocal,hz,ENNReal.ofReal_eq_zero.mpr hz']
      · simp [h]
    _ = _ := by simp
