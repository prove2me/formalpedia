-- Prove2me | solution 1 for Noba2021.Bridges.classicalCoreKilledClockAndPathMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:15:24.384255+00:00
-- url     : https://prove2.me/submissions/080fecad-3dab-416b-bc3d-9c27cc127555

import Theorems.hex_e7.hex_6f.Thm_Noba2021_Bridges_rawStrictPassageClockStopping
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021 AvramDividend.Classical
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P F)
    (a x : ℝ) :
    let X := shifted L.X x
    Measurable (fun p : ℝ≥0×Ω => X p.1 p.2) ∧
    Measurable (fun ω => (min (tauMinus X 0 ω) (tauPlus X a ω):ℝ≥0∞)) := by
  let X := shifted L.X x
  have hm (t : ℝ≥0) : Measurable (X t) :=
    measurable_const.add ((L.adapted t).mono (F.le t) le_rfl)
  let Y (ω : Ω) (t : ℝ≥0) := X t ω
  have hYm : Measurable Y := measurable_pi_lambda _ hm
  have hY (ω : Ω) (t : ℝ≥0) : ContinuousWithinAt (Y ω) (Ici t) t :=
    continuousWithinAt_const.add (L.rightCont ω t)
  constructor
  · obtain ⟨E,hEm,hE⟩ := Noba2021.Bridges.measurableCadlagPathEvaluation
    have H := hEm.comp ((hYm.comp measurable_snd).prodMk measurable_fst)
    convert H using 1
    funext p
    exact (hE _ (hY p.2) _).symm
  · obtain ⟨u,hu,_,hue⟩ := Noba2021.Bridges.rawStrictPassageClockStopping a
    obtain ⟨d,hd,_,hde⟩ := Noba2021.Bridges.rawStrictPassageClockStopping 0
    have hYm' : Measurable (fun ω : Ω => fun t : ℝ≥0 => -Y ω t) :=
      measurable_pi_lambda _ (fun t => (hm t).neg)
    have hU (ω : Ω) : u (Y ω)=tauPlus X a ω := by
      rw [hue (Y ω) (hY ω)]
      unfold firstAbove tauPlus
      congr 1
      ext t
      constructor
      · rintro ⟨s,hs,hb,he⟩
        exact ⟨s,hs,he.symm,hb⟩
      · rintro ⟨s,hs,he,hb⟩
        exact ⟨s,hs,hb,he.symm⟩
    have hD (ω : Ω) : d (fun t => -Y ω t)=tauMinus X 0 ω := by
      rw [hde (fun t => -Y ω t) (fun t => (hY ω t).neg)]
      unfold firstAbove tauMinus
      congr 1
      ext t
      constructor
      · rintro ⟨s,hs,hb,he⟩
        exact ⟨s,hs,he.symm,neg_pos.mp hb⟩
      · rintro ⟨s,hs,he,hb⟩
        exact ⟨s,hs,neg_pos.mpr hb,he.symm⟩
    have H : Measurable (fun ω => min (tauMinus X 0 ω) (tauPlus X a ω)) := by
      simpa only [Function.comp_def,hD,hU] using (hd.comp hYm').min (hu.comp hYm)
    have hId : Measurable (fun z : WithTop ℝ≥0 => (z:ℝ≥0∞)) := by
      have hC : Continuous (fun z : WithTop ℝ≥0 => (z:ℝ≥0∞)) := continuous_id
      exact hC.measurable
    exact hId.comp H
