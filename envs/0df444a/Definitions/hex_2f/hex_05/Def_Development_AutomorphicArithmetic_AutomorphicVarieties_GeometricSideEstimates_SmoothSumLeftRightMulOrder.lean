-- Prove2me | Definitions.hex_2f.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_SmoothSumLeftRightMulOrder
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_SmoothSumLeftRightMulOrder
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T01:13:10.838267+00:00
-- url     : https://prove2.me/theorems/2f057214-0f49-5121-8ead-04cb881e4c0d
-- title:
--   Smooth Sum Left Right Mul Order
-- statement:
--   Definitions and structural lemmas for Smooth Sum Left Right Mul Order, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeometricSideEstimates/SmoothSumLeftRightMulOrder.lean

import Definitions.hex_21.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_ThStmt
import Definitions.hex_d2.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_SumDer
import Definitions.hex_0e.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_QuadraticFormGradientFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Lit.Geo
open NumberField Matrix GlobalTheory.CuspRep
open scoped ContDiff
noncomputable section
namespace UpperTheory.V.Geo.SmoothSumOrder
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
end
def rmul (M : Matrix (Fin a) (Fin a) (Cinf E)) : (Fin a → Cinf E) →ₗ[ℝ] (Fin a → Cinf E) where
  toFun v := v ᵥ* M
  map_add' v w := Matrix.add_vecMul _ _ _
  map_smul' c v := Matrix.smul_vecMul _ _ _
def lmul (v : Fin a → Cinf E) : Matrix (Fin a) (Fin a) (Cinf E) →ₗ[ℝ] (Fin a → Cinf E) where
  toFun M := v ᵥ* M
  map_add' M M' := Matrix.vecMul_add _ _ _
  map_smul' c M := Matrix.vecMul_smul _ _ _
end UpperTheory.V.Geo.SmoothSumOrder


