-- Prove2me | Definitions.hex_e0.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellMulVecBasis
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellMulVecBasis
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T18:50:45.25639+00:00
-- url     : https://prove2.me/theorems/e0c2387a-da4d-54cf-b611-326d93b315e4
-- title:
--   Weyl Cell Mul Vec Basis
-- statement:
--   Definitions and structural lemmas for Weyl Cell Mul Vec Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeylCellMulVecBasis.lean

import Definitions.hex_f0.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinorCellOfParts
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_51.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightDerivativeRulePsi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ContDiff
noncomputable section
namespace Formalism.FourierDecayAlt.P.WeylCellAction
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx3
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
def lmul (M : Mx k r) : Mx k r →L[ℝ] Mx k r :=
  LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ M)
section transl
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end transl
section diff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end diff
end Formalism.FourierDecayAlt.P.WeylCellAction
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx3 Formalism.FourierDecayAlt.P.WeylCellAction
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Formalism.FourierDecayAlt.P


