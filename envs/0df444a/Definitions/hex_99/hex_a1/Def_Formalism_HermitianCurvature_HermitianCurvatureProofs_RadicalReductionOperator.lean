-- Prove2me | Definitions.hex_99.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalReductionOperator
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalReductionOperator
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:48:02.721976+00:00
-- url     : https://prove2.me/theorems/99a113f7-99a2-4388-b898-e04146fcf40c
-- title:
--   Radical Reduction Operator
-- statement:
--   Definitions and structural lemmas for Radical Reduction Operator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalReductionOperator.lean

import Definitions.hex_e4.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalReductionUnitary
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id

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
namespace Formalism.FourierDecayAlt.P.RadicalReductionOperator
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.QrD
def MxOp (k r : ℕ) : Type := Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ
instance (k r : ℕ) : NormedRing (MxOp k r) := Matrix.linftyOpNormedRing
instance (k r : ℕ) : NormedAlgebra ℂ (MxOp k r) := Matrix.linftyOpNormedAlgebra
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def toOp (k r : ℕ) : Q.Mx k r ≃ₗ[ℝ] MxOp k r where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' c x := by
    change (c • x : Q.Mx k r) = (c • (@id (MxOp k r) x))
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) c x, RCLike.real_smul_eq_coe_smul (K := ℂ) c (@id (MxOp k r) x)]
    rfl
  left_inv _ := rfl
  right_inv _ := rfl
end Formalism.FourierDecayAlt.P.RadicalReductionOperator
namespace Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P


