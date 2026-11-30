-- Prove2me | solution 1 for Scott1982.InfoSys.ApproximableMap.toElement_constMap_bot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:26:48.425283+00:00
-- url     : https://prove2.me/submissions/b184f997-fc59-46f4-86e6-aaa4e3a29be4

import Definitions.hex_c2.hex_61.Def_Scott1982_Proposition56
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_81.hex_d3.Def_Scott1982_Factoid65
import Theorems.hex_ab.hex_88.Thm_Scott1982_InfoSys_ApproximableMap_constMap_toElement


set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
open Scott1982.InfoSys.ApproximableMap
variable {α : Type*} [DecidableEq α] {A : InfoSys α}
namespace Scott1982.InfoSys.ApproximableMap
theorem _root_.solution (b : A.Element) :
    (constMap (A := unitSystem) b).toElement unitSystem.botElement = b :=
  constMap_toElement b unitSystem.botElement
end Scott1982.InfoSys.ApproximableMap
