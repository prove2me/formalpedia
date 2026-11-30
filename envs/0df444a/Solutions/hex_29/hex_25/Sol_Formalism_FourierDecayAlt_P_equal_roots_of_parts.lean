-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.equal_roots_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:55:08.213432+00:00
-- url     : https://prove2.me/submissions/3450dd2d-b938-4a00-ac69-86ed31371bd3

import Definitions.hex_66.hex_cd.Def_Formalism_HermitianCurvature_LetterProductDoubleDegreeCount
import Definitions.hex_cf.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdditiveCharacterPsi
import Definitions.hex_cc.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThresholdExponentEstimate
import Theorems.hex_a3.hex_d4.Thm_Formalism_FourierDecayAlt_P_equal_roots_determinant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : C7.DEqualOfParts := fun _ => equal_roots_determinant
end Formalism.FourierDecayAlt.P
