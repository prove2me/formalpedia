-- Prove2me | solution 1 for GlobalTheory.HaarLeftInv.det_leftMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:49:31.840487+00:00
-- url     : https://prove2.me/submissions/9ceeafa6-d54a-4c7b-b3fd-abf44c889de5

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_c9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LinearIndependentSkew
import Definitions.hex_df.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingMulLeft
import Theorems.hex_9f.hex_14.Thm_GlobalTheory_TwoSidedJac_real_jacobians


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.HaarLeftInv
namespace GlobalTheory.HaarLeftInv
theorem _root_.solution {j : ℕ} (A : Matrix (Fin j) (Fin j) ℂ) :
    LinearMap.det (leftMat A) = (‖A.det‖ ^ 2) ^ j := by
  have h := (GlobalTheory.TwoSidedJac.real_jacobians).1 j j A 1 (leftMat A) (fun T => by
    show A * T = A * T * 1
    rw [Matrix.mul_one])
  rw [h, Matrix.det_one, norm_one, one_pow, mul_one, ← pow_mul]
end GlobalTheory.HaarLeftInv
