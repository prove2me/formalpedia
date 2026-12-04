-- Prove2me | solution 1 for traceSubtypeLawEqOfAmbientMapLawEqV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:02:20.656726+00:00
-- url     : https://prove2.me/submissions/646ec19e-23f9-4243-ac1a-361a5361f10a

import Mathlib.MeasureTheory.Measure.Map
open MeasureTheory Set
set_option autoImplicit false

/-- The trace sigma algebra remembers every relevant observable of the restricted domain.
The valid subset itself need not be measurable in the ambient space. -/
theorem solution
    {Ω Ξ A : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace A]
    (P : Measure Ω) (Q : Measure Ξ) (valid : A → Prop)
    (X : Ω → Subtype valid) (Y : Ξ → Subtype valid)
    (hX : Measurable X) (hY : Measurable Y)
    (he : P.map (fun w => (X w : A)) = Q.map (fun v => (Y v : A))) :
    P.map X = Q.map Y := by
  ext s hs
  obtain ⟨u,hu,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  rw [Measure.map_apply hX hs, Measure.map_apply hY hs]
  have hXm : Measurable (fun w => (X w : A)) := measurable_subtype_coe.comp hX
  have hYm : Measurable (fun w => (Y w : A)) := measurable_subtype_coe.comp hY
  have hap := congrArg (fun m : Measure A => m u) he
  change P.map (fun w => (X w : A)) u = Q.map (fun w => (Y w : A)) u at hap
  rw [Measure.map_apply hXm hu, Measure.map_apply hYm hu] at hap
  exact hap

