-- Prove2me | solution 2 for Kyprianou.Ch10.Draft.guard_mass_sInf_empty
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T06:51:56.479181+00:00
-- url     : https://prove2.me/submissions/18efe822-70cb-426b-bf20-d3476b72771a

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
theorem solution : sInf (∅ : Set Kyprianou.Ch10.Mass) = ⊤ := by
  exact WithTop.sInf_empty
