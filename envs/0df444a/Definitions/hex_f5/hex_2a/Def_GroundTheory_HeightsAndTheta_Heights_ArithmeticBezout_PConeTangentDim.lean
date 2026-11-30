-- Prove2me | Definitions.hex_f5.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeTangentDim
-- name    : GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeTangentDim
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:34:22.182692+00:00
-- url     : https://prove2.me/theorems/f52a2641-d53c-438f-aec7-efcb26503a9a
-- title:
--   PCone Tangent Dim
-- statement:
--   Definitions and structural lemmas for PCone Tangent Dim, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PConeTangentDim.lean

import Mathlib
import Definitions.hex_2b.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeTangentDim
import Definitions.hex_c3.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeKrullDimLe
import Definitions.hex_82.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeTangentAverage
import Definitions.hex_bf.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StFrameJacobianGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Module
open scoped ENNReal
noncomputable section
variable {n : ℕ}
def HermNorm.pointEquiv (h : HermNorm n) : EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] (Fin n → ℂ) :=
  (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).trans
    (Matrix.toLinearEquiv' h.mat.transpose
      (Matrix.invertibleOfIsUnitDet _ (by rw [Matrix.det_transpose]; exact h.isUnit_det)))
end
end GroundTheory.Heights₂.Heights


