-- Prove2me | Definitions.hex_53.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobianActionUpperRightBlockExpCoords
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobianActionUpperRightBlockExpCoords
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:34:47.507049+00:00
-- url     : https://prove2.me/theorems/534cea59-e03e-52ec-89a1-e2678f34a934
-- title:
--   Jacobian Action Upper Right Block Exp Coords
-- statement:
--   Definitions and structural lemmas for Jacobian Action Upper Right Block Exp Coords, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacobianActionUpperRightBlockExpCoords.lean

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_f2.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasFDerivAtOfCompImmersion
import Definitions.hex_04.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsDetUnitaryMulMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
namespace GlobalTheory.PolarU
noncomputable def jacMul {m n : Type} [Fintype m] [Fintype n] (U : Matrix m m ℂ) (V : Matrix n n ℂ) :
    (m → n → ℂ) →ₗ[ℝ] (m → n → ℂ) where
  toFun Z := fun i j => (U * Matrix.of Z * V) i j
  map_add' Z W := by
    have : Matrix.of (Z + W) = Matrix.of Z + Matrix.of W := rfl
    rw [this, Matrix.mul_add, Matrix.add_mul]; rfl
  map_smul' t Z := by
    have : Matrix.of (t • Z) = t • Matrix.of Z := rfl
    rw [this, Matrix.mul_smul, Matrix.smul_mul]; rfl
end GlobalTheory.PolarU


