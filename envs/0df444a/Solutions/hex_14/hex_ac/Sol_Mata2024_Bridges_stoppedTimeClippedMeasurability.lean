-- Prove2me | solution 1 for Mata2024.Bridges.stoppedTimeClippedMeasurability
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:40:18.584631+00:00
-- url     : https://prove2.me/submissions/ca0abfff-5914-4c80-ab2f-d4b7ea9a1a85

import Mathlib
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ)
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (t : ℝ≥0) : Measurable[F t] (fun ω => min t (τ ω)) := by
  apply measurable_of_Iic
  intro u
  by_cases hu : t ≤ u
  · have H : (fun ω => min t (τ ω)) ⁻¹' Iic u = univ :=
      eq_univ_of_forall (fun _ => (min_le_left _ _).trans hu)
    rw [H]
    exact @MeasurableSet.univ _ (F t)
  · have H : (fun ω => min t (τ ω)) ⁻¹' Iic u =
        {ω | (τ ω : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)} := by
      ext ω
      change min t (τ ω) ≤ u ↔ (τ ω : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)
      rw [min_le_iff,WithTop.coe_le_coe]
      exact or_iff_right hu
    rw [H]
    exact (F.mono (le_of_not_ge hu)) _ (hτ u)
