-- Prove2me | solution 3 for Kyprianou.Ch10.Draft.guard_mass_sInf_empty
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T06:52:09.176554+00:00
-- url     : https://prove2.me/submissions/1d752152-4690-43f1-bad4-a4f33a23372b

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
theorem solution : sInf (∅ : Set Kyprianou.Ch10.Mass) = ⊤ := by
  exact WithTop.sInf_empty
