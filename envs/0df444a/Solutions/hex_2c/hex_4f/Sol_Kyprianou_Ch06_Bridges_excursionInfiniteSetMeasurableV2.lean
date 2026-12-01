-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.excursionInfiniteSetMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:22:56.742036+00:00
-- url     : https://prove2.me/submissions/7f1d488c-6b1b-417e-a3be-9b1d7c00381f

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    (hMeas : Measurable Kyprianou.Ch06.excursionLifetimeV2) :
    MeasurableSet {z : Kyprianou.Ch06.ExcursionMarkV2 | Kyprianou.Ch06.excursionLifetimeV2 z = ⊤} := by
  have h : {z : Kyprianou.Ch06.ExcursionMarkV2 | Kyprianou.Ch06.excursionLifetimeV2 z = ⊤}
      = Kyprianou.Ch06.excursionLifetimeV2 ⁻¹' {⊤} := rfl
  rw [h]
  exact hMeas (measurableSet_singleton ⊤)
