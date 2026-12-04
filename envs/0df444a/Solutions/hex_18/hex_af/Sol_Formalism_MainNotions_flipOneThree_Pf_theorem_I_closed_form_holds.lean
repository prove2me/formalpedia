-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.theorem_I_closed_form_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:01:47.912158+00:00
-- url     : https://prove2.me/submissions/63bbc0b6-3204-4e3d-ba68-71f36ccbe054

import Definitions.hex_e7.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ModelIdentificationHolds
import Definitions.hex_3f.hex_c3.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_PbSmithLam
import Definitions.hex_47.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TauP
import Definitions.hex_f3.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor
import Theorems.hex_21.hex_93.Thm_Formalism_MainNotions_flipOneThree_Pf_qPh_proved
import Theorems.hex_8e.hex_9f.Thm_Formalism_MainNotions_flipOneThree_Pf_theorem_I_of_pairing_GL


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
theorem _root_.solution (D : Formalism.BasicNotions.D7) : SecondPartClosed D :=
  theorem_I_of_pairing_GL D qPh_proved
end Formalism.MainNotions.flipOneThree.Pf
