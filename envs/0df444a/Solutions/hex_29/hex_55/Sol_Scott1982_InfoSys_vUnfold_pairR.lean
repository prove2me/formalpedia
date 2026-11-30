-- Prove2me | solution 1 for Scott1982.InfoSys.vUnfold_pairR
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:29:08.182805+00:00
-- url     : https://prove2.me/submissions/d1f68e09-e137-462d-b3cc-709dcea89e40

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_56.hex_5d.Def_Scott1982_Factoid83

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
namespace Scott1982.InfoSys
theorem _root_.solution (y : VToken) :
    vUnfold (.pairR y) = ⟨(.bot, y), Or.inl rfl⟩ := rfl
end Scott1982.InfoSys
