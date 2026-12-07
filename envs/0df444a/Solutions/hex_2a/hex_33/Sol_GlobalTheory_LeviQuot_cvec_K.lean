-- Prove2me | solution 1 for GlobalTheory.LeviQuot.cvec_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:48:47.131328+00:00
-- url     : https://prove2.me/submissions/0e7b57ca-2b0b-4f15-b91f-02c8e76c15b5

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeFinIntEq
import Definitions.hex_42.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeATripleStabilizer
import Theorems.hex_38.hex_c8.Thm_GlobalTheory_LeviQuot_incV_vecMul
import Theorems.hex_7b.hex_32.Thm_GlobalTheory_LeviQuot_incV_zero
import Theorems.hex_e2.hex_69.Thm_GlobalTheory_LeviQuot_transpose_cvec
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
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
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E)
variable {n b : ℕ}
variable {J : Matrix (Fin n) (Fin n) E} {ι : Matrix (Fin n) (Fin b) E} {J₁ : Matrix (Fin b) (Fin b) E}
  {x y : Fin n → E} {K : Matrix (Fin n) (Fin n) (AE F E)} {l : (AE F E)ˣ}
namespace GlobalTheory.LeviQuot
theorem _root_.solution (hcx : cvec σ J x ᵥ* ι = 0) (hU : Kᵀ * incM F J * K.map (cA σ) = incM F J)
    (hK : K *ᵥ incV F x = (l : AE F E) • incV F x) : incV F (cvec σ J x) ᵥ* (K * incM F ι) = 0 := by
  have hu : IsUnit (cA σ (l : AE F E)) := l.isUnit.map (cA σ)
  have h2 : Kᵀ *ᵥ incV F (cvec σ J x) = (↑hu.unit⁻¹ : AE F E) • incV F (cvec σ J x) := by
    have h := transpose_cvec σ hU hK
    calc Kᵀ *ᵥ incV F (cvec σ J x) = ((↑hu.unit⁻¹ : AE F E) * cA σ (l : AE F E)) • (Kᵀ *ᵥ incV F (cvec σ J x)) := by
          rw [IsUnit.val_inv_mul, one_smul]
      _ = (↑hu.unit⁻¹ : AE F E) • incV F (cvec σ J x) := by rw [← smul_smul, h]
  rw [← vecMul_vecMul, ← Matrix.mulVec_transpose K, h2, smul_vecMul, incV_vecMul, hcx, incV_zero, smul_zero]
end GlobalTheory.LeviQuot
