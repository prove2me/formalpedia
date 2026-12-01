-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailRemainingLifeCompMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:15:47.323216+00:00
-- url     : https://prove2.me/submissions/03abe9d2-663a-41fa-878a-6924ac98753c

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_e5.hex_a4.Thm_Kyprianou_Ch06_Bridges_tailRemainingLifeMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (life : Omega → WithTop NNReal) (hLife : Measurable life)
    (s : NNReal) :
    Measurable (fun w : Omega => if life w = ⊤ then (⊤ : WithTop NNReal) else (((life w).untopD 0 - s : NNReal) : WithTop NNReal)) := by
  exact (Kyprianou.Ch06.Bridges.tailRemainingLifeMeasurableV2 s).comp hLife
