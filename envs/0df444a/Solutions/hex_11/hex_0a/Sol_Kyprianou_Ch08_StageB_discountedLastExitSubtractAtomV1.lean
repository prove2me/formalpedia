-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.discountedLastExitSubtractAtomV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:33:12.569617+00:00
-- url     : https://prove2.me/submissions/ed9053bd-ee67-4cf5-bfc8-f0edf45272f5

import Theorems.hex_36.hex_4d.Thm_Kyprianou_Ch08_StageB_discountedMean_eq_lastThresholdLIntegralV1
import Theorems.hex_d9.hex_bd.Thm_Kyprianou_Ch08_StageB_lastExitShifted_threshold_jointMeasurableV1
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_d0.hex_3d.Thm_Kyprianou_Ch08_StageB_neverNegative_iff_densePositiveV1
import Theorems.hex_66.hex_e6.Thm_Kyprianou_Ch08_StageB_lastExitShifted_le_iff_futureNonnegativeV1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (q y : ℝ) (hq : 0 < q) :
    (∫ w, discountedPositiveLastExit D.X q y w ∂P) =
      (∫ w, discountedAt q (lastExitShifted D.X y w) ∂P) -
        (P {w | NeverNegative D.X y w}).toReal := by
  classical
  obtain ⟨F,A,hPath,_⟩ := source_result81_filtered_avram_model Ω P D ψ hψ
  let τ := lastExitShifted A.X y
  let B := {w | τ w = 0}
  have hXm (t : ℝ≥0) : Measurable (A.X t) := (A.adapted t).mono (F.le t) le_rfl
  have hJoint := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation A.X hXm A.rightCont
  have hThresh := lastExitShifted_threshold_jointMeasurableV1 A.X y hJoint A.rightCont
  have hB : MeasurableSet B := by
    convert measurable_prodMk_left (x := (0 : ℝ≥0)) hThresh using 1
    ext w
    change τ w = 0 ↔ τ w ≤ (0 : WithTop ℝ≥0)
    exact ⟨fun h => h.le, fun h => le_antisymm h bot_le⟩
  have hInt := (discountedMean_eq_lastThresholdLIntegralV1 P τ q hq hThresh).1
  have hOne : Integrable (fun w => B.indicator (fun _ => (1 : ℝ)) w) P :=
    (integrable_const (1 : ℝ)).indicator hB
  have hx : (fun w => discountedPositiveLastExit A.X q y w) =
      (fun w => discountedAt q (τ w) - B.indicator (fun _ => (1 : ℝ)) w) := by
    funext w
    by_cases hw : τ w = 0
    · change (if (0 : WithTop ℝ≥0) < τ w then discountedAt q (τ w) else 0) = _
      simp [hw, B, discountedAt]
    · have hp : (0 : WithTop ℝ≥0) < τ w := lt_of_le_of_ne bot_le (Ne.symm hw)
      change (if (0 : WithTop ℝ≥0) < τ w then discountedAt q (τ w) else 0) = _
      simp [hp, B, hw]
  have hOld : lastExitShifted D.X y =ᵐ[P] τ := by
    filter_upwards [hPath] with w hw
    simp only [τ, lastExitShifted, lastNegativeVisit, shifted, hw]
  have hAE₁ : (fun w => discountedPositiveLastExit D.X q y w) =ᵐ[P]
      (fun w => discountedPositiveLastExit A.X q y w) := by
    filter_upwards [hOld] with w hw
    simp only [discountedPositiveLastExit, hw, τ]
  have hAE₂ : (fun w => discountedAt q (lastExitShifted D.X y w)) =ᵐ[P]
      fun w => discountedAt q (τ w) := by
    filter_upwards [hOld] with w hw
    rw [hw]
  have hEvent : {w | NeverNegative D.X y w} =ᵐ[P] B := by
    filter_upwards [hOld] with w hw
    change NeverNegative D.X y w = (τ w = 0)
    have hg : τ w ≤ 0 ↔ NeverNegative D.X y w := by
      rw [← hw]
      simpa [NeverNegative] using lastExitShifted_le_iff_futureNonnegativeV1 D.X y w 0
    exact propext ⟨fun h => le_antisymm (hg.mpr h) bot_le, fun h => hg.mp h.le⟩
  rw [integral_congr_ae hAE₁, integral_congr_ae hAE₂, hx, integral_sub hInt hOne,
      integral_indicator_const 1 hB, smul_eq_mul, mul_one, measureReal_def, measure_congr hEvent]
