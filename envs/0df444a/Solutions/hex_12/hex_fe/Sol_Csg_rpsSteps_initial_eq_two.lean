-- Prove2me | solution 1 for Csg.rpsSteps_initial_eq_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T01:41:51.378434+00:00
-- url     : https://prove2.me/submissions/6c97f909-403f-4212-80fd-b9bb659c12cd

import Definitions.hex_24.hex_34.Def_Csg_RockPaperScissors
import Definitions.hex_24.hex_ae.Def_Csg_RewardUntilCertificate
import Definitions.hex_03.hex_13.Def_Csg_RockPaperScissorsSteps

set_option autoImplicit true
open Csg
namespace Csg
theorem _root_.solution : rpsSteps RPSState.initial = 2 := rfl
end Csg
