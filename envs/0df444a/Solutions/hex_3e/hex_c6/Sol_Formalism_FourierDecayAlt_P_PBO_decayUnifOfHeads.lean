-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBO.decayUnifOfHeads
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:07:13.094266+00:00
-- url     : https://prove2.me/submissions/f94e8084-c57e-4cfc-ae1f-8f2fbac2a73a

import Definitions.hex_46.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormFsvSubOnePow
import Definitions.hex_b2.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveDifferenceForm
import Definitions.hex_3c.hex_76.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UniformDecayOfParts
import Theorems.hex_11.hex_71.Thm_Formalism_FourierDecayAlt_P_PBO_decayUnif_of
import Theorems.hex_9f.hex_97.Thm_Formalism_FourierDecayAlt_P_wave_difference_form


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBO
open Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.PBO
theorem _root_.solution : DecayUnifOfHeads := fun hRH hHT =>
  decayUnif_of hRH hHT Formalism.FourierDecayAlt.P.wave_difference_form
end Formalism.FourierDecayAlt.P.PBO
