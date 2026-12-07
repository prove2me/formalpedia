-- Prove2me | solution 1 for GlobalTheory.T.left_inverse_extends_to_GL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:24:40.202377+00:00
-- url     : https://prove2.me/submissions/0be247a4-6d4a-49b9-bcc7-12517f759d76

import Mathlib
import Definitions.hex_b0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftInverseExtendsToGL
import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_55.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalFieldNormValuation
import Definitions.hex_c4.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftInverseExtendsToGLStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_c6.hex_20.Thm_GlobalTheory_exists_GL_cols_eq_inv_rows_eq_of_mul_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (n r : ℕ) (X : Matrix (Fin n) (Fin r) K) (L : Matrix (Fin r) (Fin n) K), L * X = 1 →
    r ≤ n ∧ ∃ C : GL (Fin n) K, ∀ (j : Fin r) (k : Fin n), (k : ℕ) = j → (∀ a, C.1 a k = X a j) ∧ ∀ a, (C⁻¹).1 k a = L j a := by
  first | exact @GlobalTheory.exists_GL_cols_eq_inv_rows_eq_of_mul_eq_one | exact GlobalTheory.exists_GL_cols_eq_inv_rows_eq_of_mul_eq_one | (intros; apply GlobalTheory.exists_GL_cols_eq_inv_rows_eq_of_mul_eq_one <;> assumption)
end _root_.GlobalTheory.T
