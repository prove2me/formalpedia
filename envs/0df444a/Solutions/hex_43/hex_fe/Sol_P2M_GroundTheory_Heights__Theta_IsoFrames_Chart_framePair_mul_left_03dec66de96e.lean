-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_framePair_mul_left_03dec66de96e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:33:01.1825+00:00
-- url     : https://prove2.me/submissions/9f519b84-0da6-4b8b-befd-790821ddd73b

import Mathlib
import Definitions.hex_7d.hex_0a.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_IsHermitianForExH
import Definitions.hex_66.hex_f3.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_FramePairAddRight
import Theorems.hex_ec.hex_99.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_cT_mul_28f9563b1483
import Theorems.hex_03.hex_4a.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_framePair_eq_7f64b62496fb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.IsoFrames
open GroundTheory.Heights₂.Theta.IsoFrames.Chart
open Matrix TensorProduct GroundTheory.Automorphic
noncomputable section
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [CommRing R] [Algebra K R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
local infixl:70 " ⬝ " => @HMul.hMul _ _ _ instHMulOfFintypeOfMulOfAddCommMonoid
variable {H : Matrix ι ι E}
namespace GroundTheory.Heights₂.Theta.IsoFrames.Chart
theorem _root_.solution {q r : ℕ} (X : Matrix ι (Fin p) (R ⊗[K] E)) (d : Matrix (Fin p) (Fin r) (R ⊗[K] E))
    (Y : Matrix ι (Fin q) (R ⊗[K] E)) :
    framePair K E R H (X * d) Y = cT K E R d * framePair K E R H X Y := by
  rw [framePair_eq, framePair_eq, cT_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
end GroundTheory.Heights₂.Theta.IsoFrames.Chart
