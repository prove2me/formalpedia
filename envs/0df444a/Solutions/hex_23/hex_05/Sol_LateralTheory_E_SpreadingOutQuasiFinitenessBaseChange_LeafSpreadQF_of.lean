-- Prove2me | solution 1 for LateralTheory.E.SpreadingOutQuasiFinitenessBaseChange.LeafSpreadQF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:16:17.228555+00:00
-- url     : https://prove2.me/submissions/93cc2442-fa75-4daf-9bbd-a1002c1a8c70

import Definitions.hex_d6.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_SpreadingOutQuasiFiniteness
import Definitions.hex_4f.hex_6c.Def_Development_EtaleCohomology_EtaleSheaves_SpreadingOutQuasiFinitenessBaseChange
import Theorems.hex_4b.hex_96.Thm_LateralTheory_E_SpreadingOutQuasiFinitenessBaseChange_spread_chain_base_change_to_larger_subalgebra
import Theorems.hex_7f.hex_44.Thm_LateralTheory_E_SpreadingOutQuasiFiniteness_LeafSpreadQF_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut
open LateralTheory LateralTheory.E LateralTheory.E.SpreadingOutQuasiFinitenessBaseChange
namespace LateralTheory.E.SpreadingOutQuasiFinitenessBaseChange
theorem _root_.solution (hSep : LateralTheory.E.LeafSpreadProperPf.LeafSpreadSeparated)
    (hSm : LateralTheory.E.SpreadingOutQuasiFiniteness.LeafSpreadSmooth1) (hG : LateralTheory.E.SpreadingOutQuasiFiniteness.LeafSpreadLQFGraph)
    (hM : LateralTheory.E.SpreadingOutQuasiFiniteness.LeafSpreadLQFMap) : LateralTheory.E.QuasiFiniteDescent.LeafSpreadQF :=
  LateralTheory.E.SpreadingOutQuasiFiniteness.LeafSpreadQF_of hSep hSm hG hM spread_chain_base_change_to_larger_subalgebra
end LateralTheory.E.SpreadingOutQuasiFinitenessBaseChange
