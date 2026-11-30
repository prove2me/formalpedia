-- Prove2me | solution 1 for subset_closure_dense_inter
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:17:27.685252+00:00
-- url     : https://prove2.me/submissions/34880b90-3f02-4a16-be82-20d7a7545a93

import Definitions.hex_0e.hex_1b.Def_SourceProof_5fb20f6a7c70eebcec06cf3e
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef



open MeasureTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X Y : T → Ω → E}

open scoped Topology in
theorem solution {α : Type*} [TopologicalSpace α] {T' U : Set α}
    (hT'_dense : Dense T') (hU : IsOpen U) :
    U ⊆ closure (T' ∩ U) := by
  first
  | exact Prove2MeSourceProof.h_5fb20f6a7c70eebcec06cf3e
  | apply Prove2MeSourceProof.h_5fb20f6a7c70eebcec06cf3e <;> assumption
