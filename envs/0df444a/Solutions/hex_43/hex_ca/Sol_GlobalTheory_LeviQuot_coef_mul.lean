-- Prove2me | solution 1 for GlobalTheory.LeviQuot.coef_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:00:38.550182+00:00
-- url     : https://prove2.me/submissions/7cd756c4-9429-424d-abb9-d81d8e7fac9d

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeFinIntEq
import Definitions.hex_42.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeATripleStabilizer
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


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
open GlobalTheory GlobalTheory.LeviQuot
open Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {n b : ℕ}
namespace GlobalTheory.LeviQuot
theorem _root_.solution {J : Matrix (Fin n) (Fin n) E} {ι : Matrix (Fin n) (Fin b) E} {J₁ : Matrix (Fin b) (Fin b) E}
    (gram : ιᵀ * J * ι.map σ = J₁) (hJ₁ : IsUnit J₁.det) : coef σ J ι J₁ * ι = 1 := by
  have e : (ι.map σ)ᵀ * Jᵀ * ι = J₁ᵀ := by
    rw [← gram, transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [coef, Matrix.mul_assoc, e]
  exact Matrix.nonsing_inv_mul _ (by rwa [det_transpose])
end GlobalTheory.LeviQuot
