-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorSurvivalEventMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:30:14.011378+00:00
-- url     : https://prove2.me/submissions/7fc415a7-108f-4997-adaa-9be01fb8880c

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_19.hex_19.Thm_Kyprianou_Ch06_Bridges_priorConfigComposeMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (life : Omega → WithTop NNReal) (hLife : Measurable life)
    (config : Omega → Measure (NNReal × ExcursionMarkV2)) (hConfig : Measurable config)
    (s : NNReal) (A : Set (Measure (NNReal × ExcursionMarkV2))) (hA : MeasurableSet A) :
    MeasurableSet {w : Omega | (s : WithTop NNReal) < life w ∧ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} := by
  have hSurv : MeasurableSet {w : Omega | (s : WithTop NNReal) < life w} :=
    hLife measurableSet_Ioi
  have hPrior : Measurable (fun w : Omega => (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) :=
    Kyprianou.Ch06.Bridges.priorConfigComposeMeasurableV2 config hConfig s
  have hPre : MeasurableSet ((fun w : Omega => (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) ⁻¹' A) :=
    hPrior hA
  have heq : {w : Omega | (s : WithTop NNReal) < life w ∧ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A}
      = {w : Omega | (s : WithTop NNReal) < life w} ∩ ((fun w : Omega => (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) ⁻¹' A) := by
    rfl
  rw [heq]
  exact hSurv.inter hPre
