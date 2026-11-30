-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.excursionMarkPoissonRandomMeasureExistsV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:20:51.923532+00:00
-- url     : https://prove2.me/submissions/51394b5e-8287-414d-9b51-5ffacd44cb5d

import Theorems.hex_91.hex_c9.Thm_Kyprianou_poissonRandomMeasureExistsGenericCh02V9
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Instantiate the proved general Poisson construction on the excursion-mark space. -/
theorem solution (n : Measure ExcursionMarkV2) [SigmaFinite n]
    [SigmaFinite (Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))] :
    ∃ (Omega : Type) (mOmega : MeasurableSpace Omega),
      letI : MeasurableSpace Omega := mOmega
      ∃ (P : Measure Omega) (hP : IsProbabilityMeasure P),
        letI : IsProbabilityMeasure P := hP
        ∃ N : Omega → Measure (NNReal × ExcursionMarkV2),
          Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P
            ((Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))).prod n) N := by
  exact Kyprianou.poissonRandomMeasureExistsGenericCh02V9 _ _
