-- Prove2me | solution 1 for LateralTheory.Fin.EtaleMayerVietorisChainsShortExact.etale_mayer_vietoris_short_exact_sequence_free_of_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:56:34.04871+00:00
-- url     : https://prove2.me/submissions/d0ad8e4b-b068-4845-965d-0ef414d33240

import Definitions.hex_26.hex_52.Def_Development_EtaleCohomology_TateTwists_EtaleFreePresheafMayerVietorisShortExactHolds
import Definitions.hex_5a.hex_6a.Def_Development_EtaleCohomology_TateTwists_EtaleChainsMayerVietorisShortExactOfFree
import Definitions.hex_cd.hex_6f.Def_Development_EtaleCohomology_TateTwists_EtaleMayerVietorisShortExactSequenceFreeOfCompon
import Theorems.hex_0b.hex_33.Thm_LateralTheory_EtaleFoundations_etale_free_presheaf_mayer_vietoris_short_exact_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.EtaleMayerVietorisChainsShortExact
namespace LateralTheory.Fin.EtaleMayerVietorisChainsShortExact
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleFreePresheafMayerVietorisShortExact := by
  apply LateralTheory.EtaleFoundations.etale_free_presheaf_mayer_vietoris_short_exact_holds
end LateralTheory.Fin.EtaleMayerVietorisChainsShortExact
