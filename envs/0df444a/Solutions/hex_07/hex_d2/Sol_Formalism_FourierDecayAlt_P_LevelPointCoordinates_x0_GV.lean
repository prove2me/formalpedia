-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LevelPointCoordinates.x0_GV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:46:54.73749+00:00
-- url     : https://prove2.me/submissions/d7d4f3e3-d5e8-4415-af40-33748c320f4b

import Definitions.hex_7f.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroKernel
import Definitions.hex_dc.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddingMapApplyFirstBlock
import Definitions.hex_ce.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UpperMinorOfLevelPoint
import Theorems.hex_0c.hex_a9.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_zfull_det
import Theorems.hex_41.hex_96.Thm_Formalism_FourierDecayAlt_P_PBE_castM_GV
import Theorems.hex_a7.hex_b7.Thm_Formalism_FourierDecayAlt_P_slice_membership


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k r j : ℕ}
namespace Formalism.FourierDecayAlt.P.LevelPointCoordinates
theorem _root_.solution (hj : j + 1 ≤ r) {Z : Matrix (Fin j) (Fin j) ℂ} {τ : ℂ} (hZ : Z.det ≠ 0) (hτ : τ ≠ 0)
    {γ : B.Mat k (r - (j + 1))} (hγ : γ ∈ B.GV k (r - (j + 1))) : x0 k r j hj Z τ γ ∈ B.GV k r := by
  have hZf : (zfull Z τ).det ≠ 0 := by rw [zfull_det]; exact mul_ne_zero hZ hτ
  have hM := (Formalism.FourierDecayAlt.P.slice_membership k (j + 1) (r - (j + 1))).1 _ γ hZf hγ
  exact Formalism.FourierDecayAlt.P.PBE.castM_GV _ hM
end Formalism.FourierDecayAlt.P.LevelPointCoordinates
