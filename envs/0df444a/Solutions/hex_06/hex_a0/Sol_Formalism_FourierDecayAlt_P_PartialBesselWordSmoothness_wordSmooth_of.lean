-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PartialBesselWordSmoothness.wordSmooth_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:50:44.480587+00:00
-- url     : https://prove2.me/submissions/360f19f7-988d-409e-9724-dee47456e396

import Definitions.hex_e8.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PartialBesselSmoothCompactSupport
import Definitions.hex_e3.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHB2
import Definitions.hex_f3.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocOfSmoothOnH
import Definitions.hex_79.hex_1f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordSmoothPartialBesselInduction
import Theorems.hex_60.hex_f4.Thm_Formalism_FourierDecayAlt_P_PartialBesselWordSmoothness_word_smooth_partial_bessel_induction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PartialBesselWordSmoothness
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.PBQ
namespace Formalism.FourierDecayAlt.P.PartialBesselWordSmoothness
theorem _root_.solution (hP : ProperDomPH) : CutHB.WordSmooth := by
  intro Wp Wq _ _ _ _ _ _ P p F j hj w hF _ e
  exact word_smooth_partial_bessel_induction hP P p F j hj hF w e
end Formalism.FourierDecayAlt.P.PartialBesselWordSmoothness
