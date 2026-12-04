-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBQ.pbF_left_rn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:19:01.332483+00:00
-- url     : https://prove2.me/submissions/28dc4d7e-9ace-441e-b3a2-a67a76e287de

import Definitions.hex_f6.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBlockActionInvariant
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StrictUpperNeg
import Definitions.hex_ba.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NegMulCCancel
import Theorems.hex_91.hex_ee.Thm_Formalism_FourierDecayAlt_P_PBQ_mp_shearE
import Theorems.hex_99.hex_02.Thm_Formalism_FourierDecayAlt_P_PBQ_leftFactor_mul_eq_shear
import Theorems.hex_33.hex_8b.Thm_Formalism_FourierDecayAlt_P_PBQ_characterProduct_shear
import Theorems.hex_41.hex_bc.Thm_Formalism_FourierDecayAlt_P_PBQ_ae_goodP
import Theorems.hex_98.hex_b4.Thm_Formalism_FourierDecayAlt_P_PBQ_castM_mul
import Theorems.hex_d2.hex_a3.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_castM_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBQ
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable {Bj : B.RealPlaceData k ρ Wp Wq}
namespace Formalism.FourierDecayAlt.P.PBQ
theorem _root_.solution (B0 : B.RealPlaceData k n Wp Wq) (e : p + ρ = n) (hz : inWb k ρ Bj.z)
    (H : B.Mat k n → (Wq →L[ℂ] Wp)) (d0 : U.RC k p ρ) (g : B.Mat k n) :
    pbF Bj B0 e H (D.castM e (U.Rn k p ρ d0) * g) =
      psi k (p + ρ) (liftVec k p ρ Bj.z) cStd (U.Rn k p ρ d0) • pbF Bj B0 e H g := by
  unfold pbF
  rw [← (mp_shearE Bj d0).integral_comp' (pbI Bj B0 e H g), ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [ae_goodP Bj] with x hx
  unfold pbI
  rw [← Matrix.mul_assoc, ← castM_mul, leftFactor_mul_eq_shear hx d0, characterProduct_shear hz hx d0, mul_smul]
  rfl
end Formalism.FourierDecayAlt.P.PBQ
