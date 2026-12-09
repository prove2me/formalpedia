-- Prove2me | solution 1 for GlobalTheory.ConeRearr.rat_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T17:38:04.942587+00:00
-- url     : https://prove2.me/submissions/d08312d6-4108-4af2-845d-473bd9df2fd9

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_73.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarFundamentalDomainParabolicIntegral
import Definitions.hex_85.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingIntegralCountable
import Definitions.hex_76.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesMeasurable
import Definitions.hex_33.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentNormalizerRational
import Definitions.hex_03.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviNormalisesUnip
import Definitions.hex_d0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFundamentalDomainEqConstantTerm
import Definitions.hex_1f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarInvAndAutOfLattice
import Definitions.hex_28.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulVecMulVecMulVec
import Definitions.hex_ba.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOfLintegral
import Theorems.hex_43.hex_fe.Thm_GlobalTheory_ConeRearr_inclR_inj
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_52.hex_e8.Thm_GlobalTheory_LeviUnitary_incM_mulVec
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_16.hex_77.Thm_GlobalTheory_StabNormal_incM_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallUnf
noncomputable section
open GlobalTheory GlobalTheory.ConeRearr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.ConeRearr
theorem _root_.solution {x : Fin n → E} (hx : x ≠ 0) {p : UA σ J} (hp : p ∈ ratU σ J) {l : (AE F E)ˣ}
    (hl : mat p *ᵥ incV F x = l.1 • incV F x) : ∃ ξ : Eˣ, l = Units.map (inclR (F := F) (AF F)).toMonoidHom ξ := by
  obtain ⟨q, hq⟩ := Subgroup.mem_subgroupOf.1 hp
  have hM : mat p = incM F q.1 := by rw [mat, ← hq]; rfl
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  rw [hM, ← GlobalTheory.StabNormal.incM_mulVec] at hl
  have e := congrFun hl i
  have e2 : l.1 = inclR (F := F) (AF F) ((q.1 *ᵥ x) i * (x i)⁻¹) := by
    rw [map_mul]
    show _ = incV F (q.1 *ᵥ x) i * _
    rw [e, Pi.smul_apply, smul_eq_mul, mul_assoc, incV, ← map_mul, mul_inv_cancel₀ hi, map_one, mul_one]
  have h0 : (q.1 *ᵥ x) i * (x i)⁻¹ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at e2
    have h1 := l.mul_inv
    rw [e2, zero_mul, ← map_one (inclR (F := F) (E := E) (AF F)), ← map_zero (inclR (F := F) (E := E) (AF F))] at h1
    exact zero_ne_one (inclR_inj h1)
  exact ⟨Units.mk0 _ h0, Units.ext e2⟩
end GlobalTheory.ConeRearr
