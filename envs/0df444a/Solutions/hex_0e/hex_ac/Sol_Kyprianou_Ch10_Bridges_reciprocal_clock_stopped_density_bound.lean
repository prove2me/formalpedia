-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.reciprocal_clock_stopped_density_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:24:06.999572+00:00
-- url     : https://prove2.me/submissions/c6671a7a-6d5a-462a-9a54-bac4b706c88f

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Theorems.hex_a0.hex_b9.Thm_Kyprianou_Ch10_Bridges_reciprocal_inverse_before_natural_past
import Theorems.hex_8d.hex_2a.Thm_Kyprianou_Ch10_Bridges_shifted_dyadic_clock_slice_measurable
import Theorems.hex_13.hex_30.Thm_Kyprianou_Ch10_Bridges_shifted_dyadic_upper_approximation
import Theorems.hex_82.hex_d2.Thm_Kyprianou_Ch10_Bridges_levy_stopped_density_of_history_slices_lower
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch10_Bridges_levy_real_natural_history_is_increasing
import Theorems.hex_8f.hex_25.Thm_Kyprianou_Ch10_Bridges_conditionedAliveDensityMeasurable
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Positivity

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Function
set_option autoImplicit false
open Kyprianou.Ch10
open Kyprianou.Ch10.Bridges
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast levyDensity)

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (x : Time) (Q : Measure Ω) (u : Mass) (N : Time)
    (hD : ∀ (t : Time) (E : Set Ω), 0 < t → MeasurableSet[levyNaturalPast X t] E →
      Q E = ∫⁻ w in E, levyDensity X x t w ∂X.law (x : ℝ)) :
    let σ := fun w => Clock.inverse (Clock.reciprocal X.path w) u
    (∫⁻ w in {w | σ w ≤ (N : Mass)}, levyDensity X x (σ w).toNNReal w ∂X.law (x : ℝ)) ≤
      Q {w | σ w ≤ (N : Mass)} := by
  intro σ
  let A := {w | σ w ≤ (N : Mass)}
  have hσ (r : Time) : MeasurableSet[levyNaturalPast X r] {w | σ w < (r : Mass)} :=
    reciprocal_inverse_before_natural_past X hX u r
  have hF := (Kyprianou.Ch10.Bridges.levy_real_natural_history_is_increasing X).1
  apply levy_stopped_density_of_history_slices_lower X hX x Q A
    (fun w => (σ w).toNNReal)
    (fun n j => ((j : Time) + 1) / (2 : Time)^n)
    (fun n w => Nat.ceil ((σ w).toNNReal * (2 : Time)^n))
  · intro n j
    positivity
  · exact shifted_dyadic_clock_slice_measurable (levyNaturalPast X) hF σ hσ N
  · exact hD
  · exact fun t => (Kyprianou.Ch10.Bridges.conditionedAliveDensityMeasurable X hX x t).1
  · exact Eventually.of_forall (fun w => shifted_dyadic_upper_approximation ((σ w).toNNReal))
