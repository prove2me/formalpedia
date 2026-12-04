-- Prove2me | solution 1 for GlobalTheory.GLq.Opp.eN_comm
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T15:11:35.330327+00:00
-- url     : https://prove2.me/submissions/60700e2a-b1f8-4f10-b57b-30757dff0c96

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_e5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfIrrCharacterOrthogonalCentralStatement
import Definitions.hex_08.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GroupAlgebraTraceIdempotentAndIrreducibleDegreeStatement
import Definitions.hex_e2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraFrobeniusReciprocityStatement
import Definitions.hex_3c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLnStatement
import Definitions.hex_a2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesCentralIdempotentLawsStatement
import Definitions.hex_78.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelMulOfConstituentStatement
import Definitions.hex_81.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntertwinerUnipotentInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.GLq GlobalTheory.GLp Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.Opp
variable {g : ℕ} [Fact g.Prime] {k l n : ℕ}
theorem solution (σ : Fin k ⊕ Fin l ≃ Fin n) (x : Gn g k) (y : Gn g l) (c : ℂ) :
    Commute (eN g σ) (MonoidAlgebra.single (par σ x 0 y) c) := by
  have hmul : ∀ B : Matrix (Fin k) (Fin l) (ZMod g), par σ 1 B 1 * par σ x 0 y =
      par σ x 0 y * par σ 1 (((x⁻¹ : Gn g k) : Mt g k) * B * (y : Mt g l)) 1 := by
    intro B
    ext1
    simp only [par, Units.val_mul, Units.val_one, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply]
    congr 1
    simp [← Matrix.mul_assoc]
  let e : Matrix (Fin k) (Fin l) (ZMod g) ≃ Matrix (Fin k) (Fin l) (ZMod g) :=
    { toFun := fun B => ((x⁻¹ : Gn g k) : Mt g k) * B * (y : Mt g l)
      invFun := fun B => (x : Mt g k) * B * ((y⁻¹ : Gn g l) : Mt g l)
      left_inv := fun B => by
        simp only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
        simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      right_inv := fun B => by
        simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
        simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one] }
  unfold eN
  rw [Commute, SemiconjBy, Finset.sum_mul, Finset.mul_sum]
  simp only [MonoidAlgebra.single_mul_single, hmul]
  conv_rhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl (fun B _ => ?_)
  rw [mul_comm]
  rfl
