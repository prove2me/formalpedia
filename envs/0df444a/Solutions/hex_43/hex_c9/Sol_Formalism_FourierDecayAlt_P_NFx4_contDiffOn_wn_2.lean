-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx4.contDiffOn_wn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:06:03.300906+00:00
-- url     : https://prove2.me/submissions/71ef8c99-929d-4f12-bbc4-58afebb5ce7d

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_8b.hex_dc.Thm_Formalism_FourierDecayAlt_P_NFx4_contDiffOn_iter_dZ
import Theorems.hex_93.hex_2d.Thm_Formalism_FourierDecayAlt_P_NFx4_contDiffOn_iter_dZb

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
theorem _root_.solution (hU : IsOpen U) {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f U) (j l : ℕ) :
    ContDiffOn ℝ ∞ (wn j l f) U :=
  contDiffOn_iter_dZ hU (contDiffOn_iter_dZb hU hf l) j
end Formalism.FourierDecayAlt.P.NFx4
