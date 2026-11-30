-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.mu_twist_quotient_embeds_in_unit_torsor_presheaf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:43:36.46448+00:00
-- url     : https://prove2.me/submissions/0fd24944-6e0a-47dd-bba8-04a87e56d02c

import Definitions.hex_9f.hex_75.Def_Development_EtaleCohomology_TateTwists_ExistsEtaleMonoMuTwistIntoTorsorSheafOfMuQuotientAndPreshe
import Definitions.hex_50.hex_60.Def_Development_EtaleCohomology_TateTwists_MuTwistQuotientEmbedsInUnitTorsorPresheaf
import Theorems.hex_fe.hex_48.Thm_LateralTheory_EtaleFoundations_KTP_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations
namespace LateralTheory.EtaleFoundations
theorem _root_.solution : MuTwistQuotientEmbedsInUnitTorsorPresheaf := KTP.main
end LateralTheory.EtaleFoundations
