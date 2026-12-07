-- Prove2me | solution 1 for GlobalTheory.LieFock.HM_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:32:08.724573+00:00
-- url     : https://prove2.me/submissions/d2cfaf51-4990-4d0f-b4da-900c678b1909

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_e7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtWeilRepRealOneParamAdelicPoint
import Definitions.hex_cb.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaKernelLieActionThroughWeylAlgebra
import Definitions.hex_c3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilDatumGeneratorRealOneParamGroup
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_c8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumFockOfThetaSquareIntegrable
import Definitions.hex_1c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulNonsingInvCancelRightGram
import Theorems.hex_23.hex_fc.Thm_GlobalTheory_LieFock_blk_diagonal
import Theorems.hex_9c.hex_64.Thm_GlobalTheory_LieFock_Jm_eq
import Theorems.hex_bc.hex_6e.Thm_GlobalTheory_LieFock_gram_mul
import Theorems.hex_a8.hex_45.Thm_GlobalTheory_LieFock_fr_det
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_34.hex_2b.Thm_Formalism_L2_Pj_gram_mul
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_33.hex_85.Thm_GlobalTheory_RealWeil_blk_conjTranspose
import Theorems.hex_77.hex_b4.Thm_GlobalTheory_RealWeil_two_im_pos
import Theorems.hex_da.hex_bf.Thm_GlobalTheory_SmoothAutCheck_gramAt_unit
import Theorems.hex_13.hex_c6.Thm_GlobalTheory_SmoothForms_RealPts_gramAt_unit
import Theorems.hex_8a.hex_43.Thm_GlobalTheory_VacuumFockLaws_Jm_eq
import Theorems.hex_9b.hex_98.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_gram_mul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieFock
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators Complex
open scoped Classical Real ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V W : HSp D} (A : Fr V) (B : Fr W)
namespace GlobalTheory.LieFock
theorem _root_.solution : (HM V W)⁻¹ = uM A B *
    (diagonal fun k => (cc D k.2)⁻¹ * sgn (B.ε k.2 k.1.1) * sgn (A.ε k.2 k.1.2)) * (uM A B)ᴴ := by
  refine inv_eq_right_inv ?_
  rw [← blk_diagonal (fun τ i => (cc D τ)⁻¹ * sgn (B.ε τ i)) fun τ j => sgn (A.ε τ j), uM, HM, blk_conjTranspose,
    blk_mul, blk_mul, blk_mul, ← blk_one]
  congr 1 <;> funext τ
  · have e : (diagonal fun i => (cc D τ)⁻¹ * sgn (B.ε τ i)) = (cc D τ)⁻¹ • Formalism.REAL.Jm (B.ε τ) := by
      rw [Jm_eq, ← diagonal_smul]
      rfl
    rw [e, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, gram_mul (fr_det B τ) (B.fr_gram τ),
      smul_smul]
    exact (congrArg (· • (1 : Matrix _ _ ℂ)) (mul_inv_cancel₀ (two_im_pos τ).ne')).trans (one_smul _ _)
  · rw [← Jm_eq, ← Matrix.mul_assoc, A.fr_gram, mul_nonsing_inv _ (GlobalTheory.SmoothForms.RealPts.gramAt_unit V τ)]
end GlobalTheory.LieFock
