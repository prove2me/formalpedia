-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.contDiffOn_wd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:00:03.24599+00:00
-- url     : https://prove2.me/submissions/23357084-58f4-440d-8340-f83d5ed7ea80

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_a3.hex_ea.Thm_Formalism_FourierDecayAlt_P_NFx4_contDiffOn_dZ
import Theorems.hex_a0.hex_8e.Thm_Formalism_FourierDecayAlt_P_NFx4_contDiffOn_dZb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {U : Set ℂ}
namespace Formalism.FourierDecayAlt.P.NFx4
theorem _root_.solution (hU : IsOpen U) {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f U) (w : List Bool) :
    ContDiffOn ℝ ∞ (wd w f) U := by
  induction w with
  | nil => exact hf
  | cons b w ih =>
    cases b
    · exact contDiffOn_dZ hU ih
    · exact contDiffOn_dZb hU ih
end Formalism.FourierDecayAlt.P.NFx4
