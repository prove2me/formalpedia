-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.TVCrdAlg.cont_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:06:10.744914+00:00
-- url     : https://prove2.me/submissions/432601e3-43c4-48cf-acaa-48346efa3128

import Definitions.hex_db.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCut
import Definitions.hex_30.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCrdAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.TVCrdAlg
variable {R : Type*} [Ring R]
namespace Formalism.FourierDecayAlt.P.CutMP.TVCrdAlg
theorem _root_.solution (D e : ℕ → R) (a : ℕ) : cont D e a 0 = 1 := rfl
end Formalism.FourierDecayAlt.P.CutMP.TVCrdAlg
