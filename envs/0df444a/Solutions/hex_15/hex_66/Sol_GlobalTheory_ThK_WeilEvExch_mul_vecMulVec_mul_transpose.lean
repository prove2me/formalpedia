-- Prove2me | solution 1 for GlobalTheory.ThK.WeilEvExch.mul_vecMulVec_mul_transpose
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T17:17:16.406179+00:00
-- url     : https://prove2.me/submissions/7d48c416-d233-48ad-8d33-2d4c1a1d50e2

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ee.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfMemSchA
import Definitions.hex_78.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairDoubleDescentStatement
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_d1.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementSkewGood
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_c0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationTriplePeriodCaseA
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
theorem _root_.solution {R : Type} [CommRing R] {k l p q : ℕ} (A : Matrix (Fin l) (Fin k) R)
    (a : Fin k → R) (b : Fin p → R) (M : Matrix (Fin q) (Fin p) R) :
    A * Matrix.vecMulVec a b * Mᵀ = Matrix.vecMulVec (A *ᵥ a) (M *ᵥ b) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
