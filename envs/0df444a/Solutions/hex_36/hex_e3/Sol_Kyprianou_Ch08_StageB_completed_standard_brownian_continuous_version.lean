-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.completed_standard_brownian_continuous_version
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:37:55.006912+00:00
-- url     : https://prove2.me/submissions/cf45f1e7-1d4c-4428-b25f-7c16652d631d

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Definitions.hex_b8.hex_29.Def_Kyprianou_Ch01_McKeanBrownianStopping
import Theorems.hex_91.hex_dd.Thm_AvramDividend_Classical_avram_bv_residual9_isLevyProcess_of_ae_time_sections

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Kyprianou.Ch01 Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- On a complete space a standard Brownian process has a section
measurable, everywhere-continuous version, agreeing for all times
on one conull event. This version carries its exact linear Brownian law. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [P.IsComplete]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsStandardBrownian P B) (hM : ∀ t, Measurable (B t)) :
    ∃ Y : ℝ≥0 → Ω → ℝ,
      (∀ᵐ w ∂P, ∀ t, Y t w = B t w) ∧
      (∀ t, Measurable (Y t)) ∧
      (∀ w, Continuous (fun t => Y t w)) ∧
      IsStandardBrownian P Y ∧ IsLinearBrownian P Y 1 0 := by
  classical
  let G : Set Ω := {w | Continuous (fun t => B t w)}
  have hG : G ∈ ae P := hB.2.1.mono fun _ hw => hw.2
  have hGm : MeasurableSet G := by
    simpa only [compl_compl] using (measurableSet_of_null (mem_ae_iff.mp hG)).compl
  let Y (t : ℝ≥0) : Ω → ℝ := G.indicator (B t)
  have h0 (w : Ω) : Y 0 w = 0 := by
    simp [Y, hB.1.start_zero]
  have he : ∀ᵐ w ∂P, ∀ t, Y t w = B t w := by
    filter_upwards [hG] with w hw
    intro t
    exact Set.indicator_of_mem hw _
  have hYm (t : ℝ≥0) : Measurable (Y t) := (hM t).indicator hGm
  have hYc (w : Ω) : Continuous (fun t => Y t w) := by
    by_cases hw : w ∈ G
    · simpa [Y, hw] using (show Continuous (fun t => B t w) from hw)
    · simpa [Y, hw] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))
  have hYc' : ∀ᵐ w ∂P, IsCadlag (fun t => Y t w) := by
    exact ae_of_all P fun w t => ⟨(hYc w).continuousWithinAt, Y t w,
      (hYc w).continuousWithinAt⟩
  have hsection (t : ℝ≥0) : Y t =ᵐ[P] B t := he.mono fun _ hw => hw t
  have hYL := AvramDividend.Classical.avram_bv_residual9_isLevyProcess_of_ae_time_sections
    B Y hB.1 h0 hYm hYc' hsection
  have hchar (t : ℝ≥0) (θ : ℝ) : charFun (P.map (Y t)) θ =
      Complex.exp ((-((t : ℝ) * θ^2 / 2) : ℂ)) := by
    rw [Measure.map_congr (hsection t)]
    exact hB.2.2 t θ
  refine ⟨Y, he, hYm, hYc, ⟨hYL, ae_of_all P fun w => ⟨h0 w, hYc w⟩, hchar⟩,
    ⟨hYL, ae_of_all P hYc, ?_⟩⟩
  intro t θ
  rw [hchar]
  congr 1
  push_cast
  ring
