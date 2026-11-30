-- Prove2me | solution 1 for Scott1982.InfoSys.uForgetFinset_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:10:50.241445+00:00
-- url     : https://prove2.me/submissions/99640168-5035-4841-a186-12c78414e370

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_56.hex_5d.Def_Scott1982_Factoid83

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
namespace Scott1982.InfoSys
theorem _root_.solution : uForgetFinset (∅ : Finset UToken) = ∅ := rfl
end Scott1982.InfoSys
