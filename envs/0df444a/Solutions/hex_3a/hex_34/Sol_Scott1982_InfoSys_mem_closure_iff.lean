-- Prove2me | solution 1 for Scott1982.InfoSys.mem_closure_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:14:28.675141+00:00
-- url     : https://prove2.me/submissions/69141628-2bbd-467d-a334-8b346bda69be

import Definitions.hex_c7.hex_b6.Def_Scott1982_Proposition23
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution {u : Finset α} (hu : u ∈ sys.Con) {X : α} :
    X ∈ (sys.closure u hu).carrier ↔ sys.Ent u X := Iff.rfl
end Scott1982.InfoSys
