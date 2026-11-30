-- Prove2me | solution 1 for GlobalTheory.TensorValue.interpolation_inverse_matrix_sum_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:21:27.377821+00:00
-- url     : https://prove2.me/submissions/b86ef2f1-17ac-45e7-8740-e668d9e3515f

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_ef.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorValueOfTriangularLaw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.TensorValue
open Formalism.L2.LamCM
namespace GlobalTheory.TensorValue
theorem _root_.solution {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] (A : Matrix ι ι K) (hA : IsUnit A)
    (c F : ι → K) : ∑ k, (∑ i, c i * A i k) * ∑ j, A⁻¹ k j * F j = ∑ i, c i * F i := by
  change (c ᵥ* A) ⬝ᵥ (A⁻¹ *ᵥ F) = c ⬝ᵥ F
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.vecMul_one]
end GlobalTheory.TensorValue
