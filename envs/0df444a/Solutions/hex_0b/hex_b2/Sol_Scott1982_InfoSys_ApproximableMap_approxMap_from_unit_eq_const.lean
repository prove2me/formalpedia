-- Prove2me | solution 1 for Scott1982.InfoSys.ApproximableMap.approxMap_from_unit_eq_const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:26:47.934948+00:00
-- url     : https://prove2.me/submissions/0d857e61-511a-40ce-b68b-786e3a8564a9

import Definitions.hex_c2.hex_61.Def_Scott1982_Proposition56
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_81.hex_d3.Def_Scott1982_Factoid65
import Theorems.hex_36.hex_ca.Thm_Scott1982_InfoSys_unitElement_eq_bot
import Theorems.hex_f8.hex_b8.Thm_Scott1982_InfoSys_ApproximableMap_constMap_unique


set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
open Scott1982.InfoSys.ApproximableMap
variable {α : Type*} [DecidableEq α] {A : InfoSys α}
namespace Scott1982.InfoSys.ApproximableMap
theorem _root_.solution (f : ApproximableMap unitSystem A) :
    f = constMap (A := unitSystem) (f.toElement unitSystem.botElement) :=
  constMap_unique (f.toElement unitSystem.botElement) f fun x => by
    rw [unitElement_eq_bot x]
end Scott1982.InfoSys.ApproximableMap
