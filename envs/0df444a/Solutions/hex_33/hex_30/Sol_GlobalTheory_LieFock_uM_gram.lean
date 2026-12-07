-- Prove2me | solution 1 for GlobalTheory.LieFock.uM_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:21:12.46824+00:00
-- url     : https://prove2.me/submissions/00655dca-581f-4b81-a8d4-b6fda4aa23fe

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
import Theorems.hex_20.hex_1e.Thm_GlobalTheory_LieFock_gram_onb
import Theorems.hex_9b.hex_8a.Thm_GlobalTheory_LieFock_gram_inv
import Theorems.hex_a8.hex_45.Thm_GlobalTheory_LieFock_fr_det
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_33.hex_85.Thm_GlobalTheory_RealWeil_blk_conjTranspose
import Theorems.hex_8a.hex_43.Thm_GlobalTheory_VacuumFockLaws_Jm_eq
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
theorem _root_.solution : (uM A B)ᴴ * HM V W * uM A B =
    diagonal fun k => cc D k.2 * sgn (B.ε k.2 k.1.1) * sgn (A.ε k.2 k.1.2) := by
  rw [← blk_diagonal (fun τ i => cc D τ * sgn (B.ε τ i)) fun τ j => sgn (A.ε τ j), uM, HM, blk_conjTranspose, blk_mul,
    blk_mul]
  congr 1 <;> funext τ
  · rw [Matrix.mul_smul, Matrix.smul_mul, gram_onb (fr_det B τ) (B.fr_gram τ), Jm_eq, ← diagonal_smul]
    rfl
  · rw [← Matrix.mul_assoc, gram_inv (fr_det A τ) (A.fr_gram τ), Jm_eq]
end GlobalTheory.LieFock
