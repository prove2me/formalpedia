-- Prove2me | solution 2 for GlobalTheory.TwoFacCore.sa_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:45:47.603287+00:00
-- url     : https://prove2.me/submissions/5076fad5-9ec4-4266-bade-356c1c94f751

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
import Theorems.hex_fb.hex_a5.Thm_GlobalTheory_TwoFacCore_selfAdj_add
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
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
theorem _root_.solution {σ : E →ₐ[F] E} {d : ℕ}
    {J K Ki : Matrix (Fin d) (Fin d) (AE F E)} (hK : Kᵀ * J * K.map (cA σ) = J) (hKi : Kiᵀ * J * Ki.map (cA σ) = J)
    (hKK : K * Ki = 1) (hKiK : Ki * K = 1) : SelfAdj σ J (K + Ki + 1 + 1) := by
  have h1 : Kᵀ * J = J * (cA σ).mapMatrix Ki := by
    calc Kᵀ * J = Kᵀ * J * ((cA σ).mapMatrix K * (cA σ).mapMatrix Ki) := by rw [← map_mul, hKK, map_one, Matrix.mul_one]
      _ = J * (cA σ).mapMatrix Ki := by rw [← Matrix.mul_assoc, AlgHom.mapMatrix_apply, hK]
  have h2 : Kiᵀ * J = J * (cA σ).mapMatrix K := by
    calc Kiᵀ * J = Kiᵀ * J * ((cA σ).mapMatrix Ki * (cA σ).mapMatrix K) := by rw [← map_mul, hKiK, map_one, Matrix.mul_one]
      _ = J * (cA σ).mapMatrix K := by rw [← Matrix.mul_assoc, AlgHom.mapMatrix_apply, hKi]
  have h3 : SelfAdj σ J (K + Ki) := by
    unfold SelfAdj
    rw [Matrix.transpose_add, Matrix.add_mul, h1, h2, map_add, Matrix.mul_add, add_comm]
  exact selfAdj_add (selfAdj_add h3 (selfAdj_one σ J)) (selfAdj_one σ J)
end GlobalTheory.TwoFacCore
