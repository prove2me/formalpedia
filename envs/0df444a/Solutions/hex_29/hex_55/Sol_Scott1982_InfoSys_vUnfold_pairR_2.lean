-- Prove2me | solution 2 for Scott1982.InfoSys.vUnfold_pairR
-- status  : ACCEPTED   (prove)
-- author  : @timmy
-- created : 2026-11-30T15:01:06.056175+00:00
-- url     : https://prove2.me/submissions/4308fea2-799f-49de-8949-fc080eb2979d

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_56.hex_5d.Def_Scott1982_Factoid83
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false

theorem solution (y : VToken) :
    vUnfold (.pairR y) = ⟨(.bot, y), Or.inl rfl⟩ := rfl
