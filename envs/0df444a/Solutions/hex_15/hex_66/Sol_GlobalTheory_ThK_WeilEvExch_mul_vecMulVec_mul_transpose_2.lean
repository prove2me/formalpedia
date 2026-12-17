-- Prove2me | solution 2 for GlobalTheory.ThK.WeilEvExch.mul_vecMulVec_mul_transpose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:23:44.212207+00:00
-- url     : https://prove2.me/submissions/8e67d84b-f154-4409-a48d-b601af471da9

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ee.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfMemSchA
import Definitions.hex_78.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairDoubleDescentStatement
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_d1.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementSkewGood
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_c0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationTriplePeriodCaseA
import Theorems.hex_1b.hex_10.Thm_P2M_GlobalTheory_ThK_WeilEvExch_mul_vecMulVec__49a00da42c65
import Theorems.hex_28.hex_9c.Thm_P2M_GlobalTheory_ThK_WeilEvExch_vecMulVec_mul_transpose__2c6b8ca6fde7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.WeilEvExch
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.WeilEvExch
theorem _root_.solution {R : Type} [CommRing R] {k l p q : ℕ} (A : Matrix (Fin l) (Fin k) R)
    (a : Fin k → R) (b : Fin p → R) (M : Matrix (Fin q) (Fin p) R) :
    A * Matrix.vecMulVec a b * Mᵀ = Matrix.vecMulVec (A *ᵥ a) (M *ᵥ b) := by
  rw [mul_vecMulVec', vecMulVec_mul_transpose']
end GlobalTheory.ThK.WeilEvExch
