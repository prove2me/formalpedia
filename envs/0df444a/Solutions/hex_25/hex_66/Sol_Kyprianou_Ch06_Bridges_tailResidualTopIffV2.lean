-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailResidualTopIffV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:05:50.965936+00:00
-- url     : https://prove2.me/submissions/6572fd91-0836-4b21-b89f-e39029f763c4

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (life : Omega → WithTop NNReal) (s : NNReal) (w : Omega) :
    ((if life w = ⊤ then (⊤ : WithTop NNReal) else ((((life w).untopD 0 - s : NNReal)) :
      WithTop NNReal)) = ⊤) ↔ life w = ⊤ := by
  by_cases h : life w = ⊤
  · simp only [h, if_true, iff_true, eq_self_iff_true]
  · simp only [h, if_false, iff_false]
    exact WithTop.coe_ne_top
