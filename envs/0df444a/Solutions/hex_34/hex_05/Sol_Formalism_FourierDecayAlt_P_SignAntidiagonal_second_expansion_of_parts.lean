-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SignAntidiagonal.second_expansion_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:21:56.204789+00:00
-- url     : https://prove2.me/submissions/2895d41f-ee8f-4c9b-83f9-f5921455f4d7

import Definitions.hex_de.hex_c5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainFirstIdentity
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_51.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightDerivativeRulePsi
import Theorems.hex_d0.hex_22.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_second_expansion_identity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SignAntidiagonal
open Formalism.FourierDecayAlt.C3 Formalism.REAL Formalism.QuantumDeterminants
namespace Formalism.FourierDecayAlt.P.SignAntidiagonal
theorem _root_.solution : ExpansionSecondCaseFromComponents := by
  unfold ExpansionSecondCaseFromComponents
  intros
  exact second_expansion_identity
end Formalism.FourierDecayAlt.P.SignAntidiagonal
