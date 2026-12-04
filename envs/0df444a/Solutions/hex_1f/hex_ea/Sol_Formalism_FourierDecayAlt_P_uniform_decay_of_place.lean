-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.uniform_decay_of_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:42:45.329102+00:00
-- url     : https://prove2.me/submissions/105f0245-5e23-4a7a-a6d9-e2ba8ab39ce9

import Definitions.hex_e1.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BuiltBoundsCompactOfParts
import Definitions.hex_53.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveDiffForm
import Definitions.hex_64.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramLocSetCApp
import Definitions.hex_27.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UniformDecayOfPlace
import Theorems.hex_3f.hex_94.Thm_Formalism_FourierDecayAlt_P_StandardPairingDecay_decayUnif_of_place

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.P.StandardPairingDecay.DecayUnifOfPlace :=
  fun hP hRH hHT hD => Formalism.FourierDecayAlt.P.StandardPairingDecay.decayUnif_of_place hP hRH hHT hD
end Formalism.FourierDecayAlt.P
