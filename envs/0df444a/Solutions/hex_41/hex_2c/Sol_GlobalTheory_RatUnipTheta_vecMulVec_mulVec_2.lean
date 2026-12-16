-- Prove2me | solution 2 for GlobalTheory.RatUnipTheta.vecMulVec_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T11:20:32.028576+00:00
-- url     : https://prove2.me/submissions/ae5e4858-1921-4bca-b2ac-ae3a34aac423

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_62.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationMapAdaptedPlaneContinuous
import Definitions.hex_d0.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentFirstStatement
import Definitions.hex_44.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentEleventh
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
noncomputable section
open GlobalTheory GlobalTheory.RatUnipTheta
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
omit [NumberField F] [NumberField E]
theorem _root_.solution {m k l : ℕ} (A : Matrix (Fin m) (Fin k) E) (v : Fin k → E) (w : Fin l → E) :
    Matrix.vecMulVec (A *ᵥ v) w = A * Matrix.vecMulVec v w := by
  ext i j
  simp [Matrix.vecMulVec_apply, Matrix.mulVec, Matrix.mul_apply, dotProduct, Finset.sum_mul, mul_assoc]
