-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceSupImpulseOccupationMassMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T14:01:39.114122+00:00
-- url     : https://prove2.me/submissions/d0a21f43-dd9b-43e6-9e6c-68e613404042

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_38.hex_9a.Def_Kyprianou_Ch08_ReflectedSupImpulse
import Theorems.hex_ae.hex_bd.Thm_Kyprianou_Ch08_StorageV2_original_measurable_allpath_cadlag_version
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Theorems.hex_4c.hex_2f.Thm_Kyprianou_Ch08_StageB_impulseReserveAndRuinJoint
import Theorems.hex_30.hex_a8.Thm_Kyprianou_Ch08_StageB_source_impulse_occupation_section_measurable_of_path_version

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (x a d y : ℝ) (hd : 0 < d) :
    Measurable (fun t : ℝ≥0 => P {w | (t : WithTop ℝ≥0) <
      Kyprianou.Ch08.StageB.supImpulseRuin D.X x a d w ∧
      a-y ≤ Kyprianou.Ch08.StageB.supImpulseReserve D.X x a d t w}) := by
  obtain ⟨Z,hZ,_,hCad,hPath⟩ :=
    Kyprianou.Ch08.StorageV2.original_measurable_allpath_cadlag_version P D.X D.levy
  have hR (w : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun s => Z s w) (Ici t) t :=
    (hCad w t).1
  have hB (w : Ω) (t : ℝ≥0) : BddAbove {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = Z s w} :=
    Kyprianou.Ch01.cadlag_runningSup_bddAbove (fun s => Z s w) (hCad w) t
  obtain ⟨hV,hτ⟩ := Kyprianou.Ch08.StageB.impulseReserveAndRuinJoint Z x a d hd hZ hR hB
  exact Kyprianou.Ch08.StageB.source_impulse_occupation_section_measurable_of_path_version
    P D.X Z x a d y (hPath.mono fun _ hw t => (hw t).symm) hV hτ
