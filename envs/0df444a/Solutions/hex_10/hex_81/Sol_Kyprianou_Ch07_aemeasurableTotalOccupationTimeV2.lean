-- Prove2me | solution 1 for Kyprianou.Ch07.aemeasurableTotalOccupationTimeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:50:07.607607+00:00
-- url     : https://prove2.me/submissions/5df11545-74bd-4f38-aa23-fdb57b9907e1

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_50.hex_4c.Def_Kyprianou_Ch07_TransienceAndRecurrence
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
open MeasureTheory Filter Set
open scoped ENNReal NNReal
set_option autoImplicit false
open Kyprianou.Ch07
theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (a : Real) : AEMeasurable (occupationTime X a) P := by
  obtain ⟨E, hE, hEa⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  let f (z : Ω × ℝ) := E ((fun t => X t z.1), z.2.toNNReal)
  have hf : Measurable f :=
    hE.comp (((measurable_pi_lambda _ hX.1).comp measurable_fst).prodMk
      (measurable_real_toNNReal.comp measurable_snd))
  let g (z : Ω × ℝ) : ENNReal := if |f z| < a then 1 else 0
  have hg : Measurable g := measurable_const.ite (measurableSet_lt hf.abs measurable_const) measurable_const
  let μ : Measure ℝ := volume.restrict (Ici 0)
  refine (Measurable.lintegral_prod_right (f := fun w t => g (w,t)) (ν := μ) hg).aemeasurable.congr ?_
  filter_upwards [hX.2.2.2.2] with w hw
  unfold occupationTime
  apply lintegral_congr
  intro t
  have he : f (w,t) = X t.toNNReal w := hEa (fun u => X u w) (fun u => (hw u).1) t.toNNReal
  simp [g, he]

