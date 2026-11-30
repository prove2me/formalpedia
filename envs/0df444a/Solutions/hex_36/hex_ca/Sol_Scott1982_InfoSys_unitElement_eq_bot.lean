-- Prove2me | solution 1 for Scott1982.InfoSys.unitElement_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:15:46.375299+00:00
-- url     : https://prove2.me/submissions/b72ec97f-7363-4210-84bd-27d674ee1bce

import Definitions.hex_c2.hex_61.Def_Scott1982_Proposition56
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_81.hex_d3.Def_Scott1982_Factoid65
import Theorems.hex_e5.hex_a5.Thm_Scott1982_InfoSys_botElement_le


set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
namespace Scott1982.InfoSys
theorem _root_.solution (x : unitSystem.Element) : x = unitSystem.botElement := by
  apply le_antisymm
  · intro a ha
    cases a
    exact trivial
  · exact botElement_le unitSystem x
end Scott1982.InfoSys
