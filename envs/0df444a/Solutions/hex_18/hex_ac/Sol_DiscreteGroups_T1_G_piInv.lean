-- Prove2me | solution 1 for DiscreteGroups.T1.G.piInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T20:37:46.625056+00:00
-- url     : https://prove2.me/submissions/7b492d24-2a97-4580-b737-e15e8b789b13

import Definitions.hex_59.hex_22.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiInvOf
import Definitions.hex_3e.hex_a6.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiClos
import Definitions.hex_3d.hex_08.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiInvTop
import Theorems.hex_7b.hex_ed.Thm_DiscreteGroups_T1_G_piClosureInv
import Theorems.hex_c0.hex_fe.Thm_DiscreteGroups_T1_G_piInv_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
namespace DiscreteGroups.T1.G
theorem _root_.solution : PositivityTheory.Rg.BcB.Desc.PiInv := piInv_of piClosureInv
end DiscreteGroups.T1.G
