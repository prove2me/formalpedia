-- Prove2me | solution 1 for LateralTheory.Fin.EtaleComplexPairingFlipExists.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:04:58.116236+00:00
-- url     : https://prove2.me/submissions/c4b367f2-c107-4a46-914a-b97703e21d21

import Definitions.hex_4e.hex_33.Def_Development_EtaleCohomology_TateTwists_IsTensorFlip
import Definitions.hex_7c.hex_74.Def_Development_EtaleCohomology_TateTwists_EtaleCupProductFlipExistsOfComponents
import Theorems.hex_df.hex_ed.Thm_LateralTheory_Fin_EtaleComplexPairingFlipExists_etale_cup_product_flip_exists_of_components

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.EtaleComplexPairingFlipExists
namespace LateralTheory.Fin.EtaleComplexPairingFlipExists
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleComplexPairingFlipExists := etale_cup_product_flip_exists_of_components
end LateralTheory.Fin.EtaleComplexPairingFlipExists
