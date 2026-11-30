-- Prove2me | solution 1 for LateralTheory.E.LeafSpreadLQFMap_vtuPfG.LeafSpreadLQFMap_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:16:14.289513+00:00
-- url     : https://prove2.me/submissions/e96315eb-e8f3-4b22-bbcf-7ead1afdd779

import Definitions.hex_2d.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_SpreadingOutLocallyQuasiFinite
import Definitions.hex_51.hex_38.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadLQFMapVtuPfG
import Theorems.hex_2b.hex_2f.Thm_LateralTheory_E_SpreadingOutLocallyQuasiFinite_LeafSpreadLQFMap_of
import Theorems.hex_20.hex_f5.Thm_LateralTheory_E_SpreadingOutLocallyQuasiFinite_quasi_finite_at_base_change_of_finite_type


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.LeafSpreadLQFMap_vtuPfG
open LateralTheory.E.SpreadingOutLocallyQuasiFinite
namespace LateralTheory.E.LeafSpreadLQFMap_vtuPfG
theorem _root_.solution (hD : LeafQFAtDescend) (hO : LeafOpenSpread) :
    LateralTheory.E.SpreadingOutQuasiFiniteness.LeafSpreadLQFMap :=
  LateralTheory.E.SpreadingOutLocallyQuasiFinite.LeafSpreadLQFMap_of quasi_finite_at_base_change_of_finite_type hD hO
end LateralTheory.E.LeafSpreadLQFMap_vtuPfG
