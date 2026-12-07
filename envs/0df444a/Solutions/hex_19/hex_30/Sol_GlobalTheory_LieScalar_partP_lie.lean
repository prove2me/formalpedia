-- Prove2me | solution 1 for GlobalTheory.LieScalar.partP_lie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:25:02.193746+00:00
-- url     : https://prove2.me/submissions/acf9d85d-834a-4615-a012-74b75316a6e0

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_1c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulNonsingInvCancelRightGram
import Definitions.hex_5a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactSubgroupsActOnFockVectorsAllSignaturesStatement
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmoothFunctionsOfClosedRightDerivatives
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_29.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasDerivAtPhiCol
import Definitions.hex_27.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieActionFockOperatorsScalarsTrace
import Theorems.hex_5e.hex_dc.Thm_GlobalTheory_LieScalar_cart_lie
import Theorems.hex_62.hex_8d.Thm_GlobalTheory_LieScalar_half_lie
import Theorems.hex_09.hex_89.Thm_GlobalTheory_LieScalar_half_conj
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators GlobalTheory.LieFock
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LieScalar
variable {n : ℕ} {F G X : Matrix (Fin n) (Fin n) ℂ} {ε : Fin n → Bool}
namespace GlobalTheory.LieScalar
theorem _root_.solution (hF : IsUnit F.det) (hG : Fᴴ * Formalism.REAL.Jm ε * F = G) (hX : Xᴴ * G + G * X = 0) :
    (partP F ε X)ᴴ * G + G * partP F ε X = 0 := by
  refine half_lie half_conj ?_
  have h := cart_lie hF hG hX
  rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_comm, hX, h, sub_zero]
end GlobalTheory.LieScalar
