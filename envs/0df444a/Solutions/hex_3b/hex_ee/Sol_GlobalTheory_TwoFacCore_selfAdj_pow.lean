-- Prove2me | solution 1 for GlobalTheory.TwoFacCore.selfAdj_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:49:20.276017+00:00
-- url     : https://prove2.me/submissions/72269b2a-019a-4d11-aff0-de98a349d0de

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_3b.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledVacuumStabilizerGaussDecompositionBigCell
import Definitions.hex_41.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInversePreservingAdelicLatticeAtPlaceStatement
import Definitions.hex_37.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowIdempotentAdelicLatticeModPrimeStatement
import Definitions.hex_8f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraceZeroAdeleUnitLatticeAtInertPlaceStatement
import Definitions.hex_a9.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSkewCayleyInertPlaceStabilizer
import Theorems.hex_0a.hex_86.Thm_GlobalTheory_TwoFacCore_selfAdj_one
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.TwoFacCore
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.TwoFacCore
theorem _root_.solution {σ : E →ₐ[F] E} {d : ℕ} {J Q : Matrix (Fin d) (Fin d) (AE F E)} (hQ : SelfAdj σ J Q) :
    ∀ n : ℕ, SelfAdj σ J (Q ^ n)
  | 0 => by rw [pow_zero]; exact selfAdj_one σ J
  | n + 1 => by
    have ih := solution hQ n
    unfold SelfAdj at *
    rw [pow_succ, Matrix.transpose_mul, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hQ, Matrix.mul_assoc, ← map_mul,
      ← pow_succ']
    rw [pow_succ]
end GlobalTheory.TwoFacCore
