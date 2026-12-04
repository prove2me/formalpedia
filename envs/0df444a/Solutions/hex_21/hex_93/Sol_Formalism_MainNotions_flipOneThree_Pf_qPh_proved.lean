-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.qPh_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:46:43.024138+00:00
-- url     : https://prove2.me/submissions/a8e80e05-d373-4101-91e2-70fa3ec1931a

import Definitions.hex_e7.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ModelIdentificationHolds
import Definitions.hex_3f.hex_c3.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_PbSmithLam
import Definitions.hex_47.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TauP
import Definitions.hex_f3.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor
import Theorems.hex_bc.hex_30.Thm_Formalism_MainNotions_flipOneThree_Pf_qPh_of_rest
import Theorems.hex_9e.hex_50.Thm_Formalism_MainNotions_flipOneThree_Pf_smithP
import Theorems.hex_b7.hex_69.Thm_Formalism_MainNotions_flipOneThree_Pf_tauP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution : QPh :=
  qPh_of_rest tauP smithP
end Formalism.MainNotions.flipOneThree.Pf
