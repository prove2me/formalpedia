-- Prove2me | solution 1 for Noba2018.Periodic.observation_clipped_section_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:46:35.871885+00:00
-- url     : https://prove2.me/submissions/59374e40-eb28-47eb-92f4-4c61f7c42410

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (T : ℕ → Ω → ℝ≥0) (hstop : ∀ n t, MeasurableSet[𝓕 t] {ω | T n ω ≤ t})
    (n : ℕ) (t : ℝ≥0) : Measurable[𝓕 t] (fun ω => L.X (min (T n ω) t) ω) := by
  have hc : Measurable[𝓕 t] (fun ω => min (T n ω) t) := by
    refine measurable_of_Iic fun y => ?_
    by_cases h : t ≤ y
    · have he : (fun ω => min (T n ω) t) ⁻¹' Iic y = univ := eq_univ_of_forall fun ω =>
        (min_le_right (T n ω) t).trans h
      rw [he]
      exact MeasurableSet.univ
    · have he : (fun ω => min (T n ω) t) ⁻¹' Iic y = {ω | T n ω ≤ y} := by
        ext ω
        simp [h]
      rw [he]
      exact 𝓕.mono (le_of_not_ge h) _ (hstop n y)
  let F : ℝ≥0 → Ω → ℝ := fun s ω => L.X (min s t) ω
  have hm (s : ℝ≥0) : Measurable[𝓕 t] (F s) :=
    (L.adapted (min s t)).mono (𝓕.mono (min_le_right _ _)) le_rfl
  have hr (ω : Ω) (s : ℝ≥0) : ContinuousWithinAt (fun u => F u ω) (Ici s) s := by
    have hc' : ContinuousWithinAt (fun u : ℝ≥0 => min u t) (Ici s) s :=
      (continuous_id.min continuous_const).continuousWithinAt
    have hmap : MapsTo (fun u : ℝ≥0 => min u t) (Ici s) (Ici (min s t)) :=
      fun u hu => show min s t ≤ min u t from min_le_min hu le_rfl
    exact ContinuousWithinAt.comp (f := fun u : ℝ≥0 => min u t) (x := s)
      (L.rightCont ω (min s t)) hc' hmap
  letI : MeasurableSpace Ω := 𝓕 t
  have hj := rightContinuous_measurable_sections_joint_evaluation F hm hr
  have he := hj.comp (hc.prodMk measurable_id)
  change Measurable (fun ω => F (min (T n ω) t) ω) at he
  simpa only [F,min_assoc,min_self] using he

