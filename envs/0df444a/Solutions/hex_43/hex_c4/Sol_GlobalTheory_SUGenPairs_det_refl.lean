-- Prove2me | solution 1 for GlobalTheory.SUGenPairs.det_refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:40:06.002648+00:00
-- url     : https://prove2.me/submissions/51040e95-fcdd-4052-8a8e-8795fa92f350

import Mathlib
import Definitions.hex_5b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncMemSUAdelic
import Definitions.hex_d6.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureDivMem
import Definitions.hex_a4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryQuasiReflectionLaws
import Definitions.hex_b2.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryMatrixEqProdQuasiReflections
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumTwistByHeckeCharactersTrivialBase
import Definitions.hex_56.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryEqProdQuasiReflectionPairs
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_8c.hex_85.Thm_GlobalTheory_UnRep_ReflLaws_hermE_eq_dot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.SUGenPairs
open GlobalTheory.UnRep Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {c : E ≃ₐ[F] E} {n : ℕ} {G : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.SUGenPairs
theorem _root_.solution (x : Fin n → E) (u : E) (hx : hermE c G x x ≠ 0) : (refl c G x u).det = u := by
  rw [GlobalTheory.UnRep.refl, ← smul_vecMulVec, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul,
    smul_eq_mul, ← ReflLaws.hermE_eq_dot, div_mul_cancel₀ _ hx]
  ring
end GlobalTheory.SUGenPairs
