-- Prove2me | Definitions.hex_69.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_PointEvaluationMultiplicativeTsum
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_PointEvaluationMultiplicativeTsum
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T01:01:25.351048+00:00
-- url     : https://prove2.me/theorems/6951ee9d-de92-53a2-b0e6-45dd35a4234c
-- title:
--   Point Evaluation Multiplicative Tsum
-- statement:
--   Definitions and structural lemmas for Point Evaluation Multiplicative Tsum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeometricSideEstimates/PointEvaluationMultiplicativeTsum.lean

import Definitions.hex_21.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_ThStmt
import Definitions.hex_cd.hex_52.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_RationalPointRetractionExistsCmDatum
import Definitions.hex_e4.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_CmDatumInfinitePlacesComplexSplit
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
def mulEquivRow {R : Type} [CommRing R] {a : ℕ} (γ : GL (Fin a) R) : (Fin a → R) ≃ (Fin a → R) where
  toFun v := v ᵥ* γ.val
  invFun v := v ᵥ* (γ⁻¹).val
  left_inv v := by
    show (v ᵥ* γ.val) ᵥ* (γ⁻¹).val = v
    rw [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
  right_inv v := by
    show (v ᵥ* (γ⁻¹).val) ᵥ* γ.val = v
    rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]
section
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]
end


