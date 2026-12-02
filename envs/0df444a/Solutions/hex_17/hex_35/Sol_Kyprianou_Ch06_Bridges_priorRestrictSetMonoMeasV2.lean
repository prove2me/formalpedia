-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorRestrictSetMonoMeasV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T02:34:40.944609+00:00
-- url     : https://prove2.me/submissions/e2739daa-6625-40f9-82f5-f2617e883899

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Theorems.hex_6c.hex_4a.Thm_Kyprianou_Ch06_Bridges_priorTailUnionCoverMeasV2
import Theorems.hex_9f.hex_dc.Thm_Kyprianou_Ch06_Bridges_priorTailRestrictOrthogonalMeasV2
import Theorems.hex_9e.hex_bb.Thm_Kyprianou_Ch06_Bridges_priorTailInterEmptyMeasV2
import Theorems.hex_b6.hex_b3.Thm_Kyprianou_Ch06_Bridges_priorTailSurvivalBoundMeasV2
import Theorems.hex_ea.hex_2c.Thm_Kyprianou_Ch06_Bridges_priorTailSurvivalMonoBoundMeasV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (life : Omega → WithTop NNReal)
    (config : Omega → Measure (NNReal × ExcursionMarkV2))
    (s : NNReal) (A B : Set (Measure (NNReal × ExcursionMarkV2))) (hAB : A ⊆ B) :
    P {w | (s : WithTop NNReal) < life w ∧ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ≤ P {w | (s : WithTop NNReal) < life w ∧ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ B} := by
  have hAll := Kyprianou.Ch06.Bridges.priorTailUnionCoverMeasV2 s
  have hMeasPrior : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := hAll.1
  have hInterThm := Kyprianou.Ch06.Bridges.priorTailInterEmptyMeasV2
  have hOrthThm := Kyprianou.Ch06.Bridges.priorTailRestrictOrthogonalMeasV2
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hBound := Kyprianou.Ch06.Bridges.priorTailSurvivalBoundMeasV2 P life config s A
  have hMono := Kyprianou.Ch06.Bridges.priorTailSurvivalMonoBoundMeasV2 P life config s s (le_refl s) A
  have hSub : {w | (s : WithTop NNReal) < life w ∧ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ⊆ {w | (s : WithTop NNReal) < life w ∧ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ B} := by
    intro w hw
    exact ⟨hw.1, hAB hw.2⟩
  have hLe : P {w | (s : WithTop NNReal) < life w ∧ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ≤ P {w | (s : WithTop NNReal) < life w ∧ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ B} := measure_mono hSub
  have hMeasPriorUse := hMeasPrior
  have hProjUse := hProj
  have hOrthUse := hOrthThm
  have hInterThmUse := hInterThm
  have hBoundUse := hBound
  have hMonoUse := hMono
  have hAllUse := hAll
  exact hLe
