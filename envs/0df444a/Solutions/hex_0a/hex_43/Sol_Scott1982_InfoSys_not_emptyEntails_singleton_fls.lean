-- Prove2me | solution 1 for Scott1982.InfoSys.not_emptyEntails_singleton_fls
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:22:45.959264+00:00
-- url     : https://prove2.me/submissions/87903c5c-84e1-47d2-91ce-3b621f0acbbd

import Mathlib.Data.Multiset.MapFold
import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_d2.hex_aa.Def_Scott1982_Factoid25
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_7f.hex_52.Def_Scott1982_Factoid75

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (A : InfoSys α) (B : InfoSys β)
open ApproximableMap
namespace Scott1982.InfoSys
theorem _root_.solution :
    ¬ EmptyEntails boolSystem ({BoolToken.fls} : Finset BoolToken) :=
  fun h => not_ent_empty_fls (h .fls (Finset.mem_singleton_self _))
end Scott1982.InfoSys
