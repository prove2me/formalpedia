-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.labelLeOrLtV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:02:31.443176+00:00
-- url     : https://prove2.me/submissions/e1fe2e19-16e1-4607-9814-a8e9f910672c

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    (s : NNReal) (a : NNReal × Kyprianou.Ch06.ExcursionMarkV2) :
    a.1 ≤ s ∨ s < a.1 := by
  exact Or.symm (lt_or_ge s a.1)
