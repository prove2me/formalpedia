-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.SteenPf.WaPf.d_tau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:46:19.287896+00:00
-- url     : https://prove2.me/submissions/29d74be9-da02-46f7-a8cb-838b47016ba8

import Definitions.hex_67.hex_e6.Def_Development_EtaleCohomology_TateTwists_EtalePrismAlexanderWhitneyHomotopyOfRelations
import Definitions.hex_c0.hex_68.Def_Development_EtaleCohomology_TateTwists_LeafWaPf
import Theorems.hex_9b.hex_1c.Thm_LateralTheory_EtaleFoundations_SteenPf_WaPf_d_tau_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.SteenPf LateralTheory.EtaleFoundations.SteenPf.WaPf
namespace LateralTheory.EtaleFoundations.SteenPf.WaPf
theorem _root_.solution {N : ℕ} (c : Pr N →₀ ℤ) : Pr.d N (tau N c) = tau N (Pr.d N c) := by
  have : (Pr.d N).comp (tau N) = (tau N).comp (Pr.d N) := by
    refine Finsupp.lhom_ext' fun z => LinearMap.ext_ring ?_
    exact d_tau_single z
  exact LinearMap.congr_fun this c
end LateralTheory.EtaleFoundations.SteenPf.WaPf
