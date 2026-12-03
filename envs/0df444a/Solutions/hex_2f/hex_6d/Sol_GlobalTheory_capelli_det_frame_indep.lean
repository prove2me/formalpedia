-- Prove2me | solution 1 for GlobalTheory.capelli_det_frame_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:02:51.688255+00:00
-- url     : https://prove2.me/submissions/f45122e8-4fdc-4a30-bec9-4cfd5476e1b2

import Mathlib
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_75.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SingleMulVecOne
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_2c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliDetFrameIndep
import Theorems.hex_77.hex_65.Thm_Formalism_FourierDecayAlt_P_QrCap_capChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
open Formalism.REAL (qdet GlRel IsHW)
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (k r : ℕ) (z : (Fin (2 * r + k + 1) → ℂ)) (π : Mx k r → (V →L[ℂ] V)) (B B' : Fin k → (Fin (2 * r + k + 1) → ℂ)), inWb k r z → 0 < Tz k r z → IsRepW k r z π → IsFrameOf k r [z] B → IsFrameOf k r [z] B' → ∀ w : ℂ, qdet (EB π B) w = qdet (EB π B') w :=
  fun _ _ _ _ _ _ _ _ _ _ hz hT hπ hB hB' w => Formalism.FourierDecayAlt.P.QrCap.capChange hz hT hπ hB hB' w
end GlobalTheory
