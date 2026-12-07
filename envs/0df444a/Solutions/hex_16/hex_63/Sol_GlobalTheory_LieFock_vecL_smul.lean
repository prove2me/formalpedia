-- Prove2me | solution 1 for GlobalTheory.LieFock.vecL_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:54.928284+00:00
-- url     : https://prove2.me/submissions/809ead7f-fbf5-4f58-a524-93c992906570

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_e7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtWeilRepRealOneParamAdelicPoint
import Definitions.hex_cb.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaKernelLieActionThroughWeylAlgebra
import Definitions.hex_c3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilDatumGeneratorRealOneParamGroup
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_c8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumFockOfThetaSquareIntegrable
import Definitions.hex_1c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulNonsingInvCancelRightGram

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
open Matrix GlobalTheory.RealWeil GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
variable {O : Type} [Fintype O] [DecidableEq O] {m n : ℕ}
omit [Fintype O]
namespace GlobalTheory.LieFock
theorem _root_.solution (τ : O) (c : ℂ) (u : Matrix (Fin m) (Fin n) ℂ) :
    vecL (Pi.single τ (c • u) : O → Matrix (Fin m) (Fin n) ℂ) =
      c • vecL (Pi.single τ u : O → Matrix (Fin m) (Fin n) ℂ) := by
  rw [Pi.single_smul']
  rfl
end GlobalTheory.LieFock
