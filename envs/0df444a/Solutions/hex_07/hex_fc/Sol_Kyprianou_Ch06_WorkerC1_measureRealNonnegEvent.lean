-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.measureRealNonnegEvent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:28:16.661168+00:00
-- url     : https://prove2.me/submissions/6889407d-b34a-4e9f-8008-80ef59ba3c4c

import Mathlib
open MeasureTheory
set_option autoImplicit false
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (E : Set Omega) :
    0 ≤ P.real E :=
  measureReal_nonneg
