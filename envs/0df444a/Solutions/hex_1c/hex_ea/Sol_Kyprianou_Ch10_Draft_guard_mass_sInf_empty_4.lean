-- Prove2me | solution 4 for Kyprianou.Ch10.Draft.guard_mass_sInf_empty
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T06:53:26.55403+00:00
-- url     : https://prove2.me/submissions/9b11e00e-bc3e-4915-b5f3-7890c1a6200c

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
theorem solution : sInf (∅ : Set Kyprianou.Ch10.Mass) = ⊤ := by
  exact WithTop.sInf_empty
