-- Prove2me | solution 1 for Scott1982.InfoSys.ApproximableMap.fixElement_le_toElement_fix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:24:43.678569+00:00
-- url     : https://prove2.me/submissions/0dea7fac-3ae2-4c81-8a6f-db8c204e9bf0

import Definitions.hex_bb.hex_d1.Def_Scott1982_Fixpoint
import Definitions.hex_2a.hex_b8.Def_Scott1982_Proposition54
import Definitions.hex_89.hex_21.Def_Scott1982_Proposition55
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_39.hex_0d.Def_Scott1982_Proposition74
import Theorems.hex_09.hex_4d.Thm_Scott1982_InfoSys_ApproximableMap_toElement_comp_fix_le
import Theorems.hex_39.hex_e6.Thm_Scott1982_InfoSys_ApproximableMap_fixElement_le_of_pre_fixed


set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
open Scott1982.InfoSys.ApproximableMap
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (A : InfoSys α) (B : InfoSys β)
namespace Scott1982.InfoSys.ApproximableMap
theorem _root_.solution (f : ApproximableMap A A) (g : ApproximableMap B B)
    (h : ApproximableMap A B)
    (hcomm : comp h f = comp g h) :
    fixElement B g ≤ h.toElement (fixElement A f) :=
  fixElement_le_of_pre_fixed B g (h.toElement (fixElement A f))
    (toElement_comp_fix_le A B f g h hcomm)
end Scott1982.InfoSys.ApproximableMap
