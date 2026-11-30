-- Prove2me | solution 1 for Scott1982.InfoSys.isTotal_of_carrier_univ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:25:18.305951+00:00
-- url     : https://prove2.me/submissions/fc408a3e-c25b-4ba2-9e3e-b2ee7edf3ca0

import Definitions.hex_04.hex_bf.Def_Scott1982_InfoSys
import Definitions.hex_9f.hex_b8.Def_Scott1982_Factoid34

set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution {x : sys.Element} (hx : x.carrier = Set.univ) :
    sys.IsTotal x := fun _ _ _ _ => hx ▸ trivial
end Scott1982.InfoSys
