-- Prove2me | solution 1 for LateralTheory.E.LeafZModInjFlatPf.LeafZModInjFlat_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:05:15.080147+00:00
-- url     : https://prove2.me/submissions/6e0b5e93-7f44-4de7-9eab-0e93ece02bfb

import Definitions.hex_f8.hex_c9.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensQIsoPf
import Definitions.hex_72.hex_93.Def_Development_EtaleCohomology_EtaleSheaves_LeafZModInjFlatPf
import Theorems.hex_bf.hex_14.Thm_LateralTheory_E_LeafZModInjFlatPf_flat_of_injective_of_ann
import Theorems.hex_33.hex_15.Thm_LateralTheory_E_LeafZModInjFlatPf_ulift_ann

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafZModInjFlatPf
universe v
namespace LateralTheory.E.LeafZModInjFlatPf
theorem _root_.solution : LateralTheory.E.LeafTensQIsoPf.LeafZModInjFlat := by
  intro q _ M _ _ hM
  exact flat_of_injective_of_ann (ulift_ann q) M hM
end LateralTheory.E.LeafZModInjFlatPf
