-- Prove2me | solution 3 for Scott1982.InfoSys.vUnfold_pairR
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:06:33.622755+00:00
-- url     : https://prove2.me/submissions/00d99ee4-8ec5-42df-bf0b-6738fb7fc5bb

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_56.hex_5d.Def_Scott1982_Factoid83
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
theorem solution (y : VToken) :
    vUnfold (.pairR y) = ⟨(.bot, y), Or.inl rfl⟩ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
