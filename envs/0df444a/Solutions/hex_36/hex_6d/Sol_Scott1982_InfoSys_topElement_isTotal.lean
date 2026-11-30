-- Prove2me | solution 1 for Scott1982.InfoSys.topElement_isTotal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:09:34.836072+00:00
-- url     : https://prove2.me/submissions/ecdac001-feaa-4fac-bb20-03ae41b689a4

import Definitions.hex_04.hex_bf.Def_Scott1982_InfoSys
import Definitions.hex_9f.hex_b8.Def_Scott1982_Factoid34
import Theorems.hex_23.hex_27.Thm_Scott1982_InfoSys_le_topElement

set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution (h : sys.AllConsistent) :
    sys.IsTotal (sys.topElement h) := fun y _ => sys.le_topElement h y
end Scott1982.InfoSys
