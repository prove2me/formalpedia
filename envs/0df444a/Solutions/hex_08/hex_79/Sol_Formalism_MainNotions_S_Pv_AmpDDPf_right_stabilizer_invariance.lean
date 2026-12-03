-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.AmpDDPf.right_stabilizer_invariance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:01:30.680153+00:00
-- url     : https://prove2.me/submissions/1d168c56-e54e-494d-8802-dab02b02acc9

import Definitions.hex_65.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpOrbOfAmpDD
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Definitions.hex_b5.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_RStabInv
import Theorems.hex_f2.hex_45.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_rStabInv_of_k

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf
open Formalism.QuantumDeterminants
namespace Formalism.MainNotions.S.Pv.AmpDDPf
theorem _root_.solution : Formalism.MainNotions.S.Pv.AmpDD.RStabInv := by
  intro k r L γ μR hk hγ _ _ hmono hμ
  exact rStabInv_of_k k r hk L γ μR hγ hmono hμ
end Formalism.MainNotions.S.Pv.AmpDDPf
