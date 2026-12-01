-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.residualZeroOfLeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:02:39.933662+00:00
-- url     : https://prove2.me/submissions/6adf1e57-d49b-4818-9f3d-a3e06cfab6b1

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    (life : WithTop NNReal) (s : NNReal)
    (hfin : life ≠ ⊤) (hle : life.untopD 0 ≤ s) :
    (if life = ⊤ then (⊤ : WithTop NNReal) else (((life.untopD 0 - s : NNReal)) : WithTop NNReal)) = (0 : WithTop NNReal) := by
  have hif : (if life = ⊤ then (⊤ : WithTop NNReal) else (((life.untopD 0 - s : NNReal)) : WithTop NNReal)) = ((((life.untopD 0 - s : NNReal)) : WithTop NNReal)) := by
    simp [hfin]
  rw [hif]
  have hsub : life.untopD 0 - s = 0 := tsub_eq_zero_of_le hle
  simp [hsub]
