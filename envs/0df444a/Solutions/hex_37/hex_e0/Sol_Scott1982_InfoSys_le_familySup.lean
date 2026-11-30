-- Prove2me | solution 1 for Scott1982.InfoSys.le_familySup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:14:50.339445+00:00
-- url     : https://prove2.me/submissions/3783b0be-c659-41a0-b2a0-139cca4294f9

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_0e.hex_6f.Def_Scott1982_Factoid42
import Definitions.hex_35.hex_1c.Def_Scott1982_Factoid43
import Theorems.hex_e1.hex_40.Thm_Scott1982_InfoSys_subset_deductiveClosure

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution (S : Set sys.Element)
    (hU : sys.IsFinitelyConsistent (sys.familyUnionCarrier S)) {x : sys.Element}
    (hx : x ∈ S) : x ≤ sys.familySup S hU := by
  intro a ha
  exact sys.subset_deductiveClosure _ hU ⟨x, hx, ha⟩
end Scott1982.InfoSys
