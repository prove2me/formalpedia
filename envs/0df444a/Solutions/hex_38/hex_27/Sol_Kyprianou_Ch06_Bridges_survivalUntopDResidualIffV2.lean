-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivalUntopDResidualIffV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:02:33.602709+00:00
-- url     : https://prove2.me/submissions/8101c68d-35fe-40ce-afc5-67dbe6758d3d

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (life : Omega → WithTop NNReal) (s : NNReal) (w : Omega)
    (hfin : life w ≠ ⊤) :
    ((s : WithTop NNReal) < life w) ↔ s < (life w).untopD 0 := by
  obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp hfin
  rw [← hx, WithTop.coe_lt_coe, WithTop.untopD_coe]
