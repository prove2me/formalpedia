-- Prove2me | solution 1 for Scott1982.InfoSys.vPairRFinset_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:28:51.547136+00:00
-- url     : https://prove2.me/submissions/501ca6ef-0779-43ae-bd25-9cc39be5f083

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_56.hex_5d.Def_Scott1982_Factoid83

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
namespace Scott1982.InfoSys
theorem _root_.solution : vPairRFinset (∅ : Finset VToken) = ∅ := rfl
end Scott1982.InfoSys
