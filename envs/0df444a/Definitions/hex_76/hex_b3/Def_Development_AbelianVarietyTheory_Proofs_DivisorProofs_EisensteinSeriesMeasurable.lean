-- Prove2me | Definitions.hex_76.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesMeasurable
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesMeasurable
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:18:54.969691+00:00
-- url     : https://prove2.me/theorems/76b38ec8-1e69-5663-b5c3-a5cdbb9f8a4a
-- title:
--   Eisenstein Series Measurable
-- statement:
--   Definitions and structural lemmas for Eisenstein Series Measurable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinSeriesMeasurable.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_4a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConeRepresentatives
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_f4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCA
import Definitions.hex_10.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExists
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_b5.hex_2a.Thm_GlobalTheory_Mem_VolExists_mat_mul
import Theorems.hex_2c.hex_57.Thm_GlobalTheory_Mem_VolExists_mat_one
import Theorems.hex_71.hex_94.Thm_GlobalTheory_Phase_IsMu_inv
import Theorems.hex_44.hex_c2.Thm_GlobalTheory_Phase_Ph_inv
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_SplitFlip_IsCoeffRing_inv
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_SplitFlip_IsRightTranslationIsometric_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_2d.hex_fc.Thm_GlobalTheory_VolPairExists_mat_mul
import Theorems.hex_34.hex_e4.Thm_GlobalTheory_VolPairExists_mat_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one


set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.ConeSmallMeas
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
theorem mat_mul (a b : UA σ J) : mat (a * b) = mat a * mat b := rfl
theorem mat_one : mat (1 : UA σ J) = 1 := rfl
theorem mulVec_inv_of (p : UA σ J) (v : Fin n → AE F E) (l : (AE F E)ˣ) (hl : mat p *ᵥ v = l.1 • v) :
    mat p⁻¹ *ᵥ v = (l⁻¹).1 • v := by
  have h : mat p⁻¹ *ᵥ (mat p *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, ← mat_mul, inv_mul_cancel, mat_one, Matrix.one_mulVec]
  rw [hl, Matrix.mulVec_smul] at h
  calc mat p⁻¹ *ᵥ v = (l⁻¹).1 • l.1 • (mat p⁻¹ *ᵥ v) := by
        rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    _ = (l⁻¹).1 • v := by rw [h]
variable (σ J) in

def lineStab (x : Fin n → E) : Subgroup (UA σ J) where
  carrier := {p | ∃ l : (AE F E)ˣ, mat p *ᵥ incV F x = l.1 • incV F x}
  one_mem' := ⟨1, by rw [mat_one, Matrix.one_mulVec, Units.val_one, one_smul]⟩
  mul_mem' := by
    rintro a b ⟨l, hl⟩ ⟨l', hl'⟩
    refine ⟨l' * l, ?_⟩
    rw [mat_mul, ← Matrix.mulVec_mulVec, hl', Matrix.mulVec_smul, hl, smul_smul, Units.val_mul]
  inv_mem' := by
    rintro a ⟨l, hl⟩
    exact ⟨l⁻¹, mulVec_inv_of a _ l hl⟩
def cf (x : Fin n → E) (i : Fin n) (p : UA σ J) : AE F E :=
  (mat p *ᵥ incV F x) i * inclR (F := F) (AF F) (x i)⁻¹
theorem incV_mul_inv (x : Fin n → E) {i : Fin n} (hxi : x i ≠ 0) :
    incV F x i * inclR (F := F) (AF F) (x i)⁻¹ = 1 := by
  rw [incV, ← map_mul, mul_inv_cancel₀ hxi, map_one]
theorem cf_eq (x : Fin n → E) {i : Fin n} (hxi : x i ≠ 0) (p : UA σ J) (l : AE F E)
    (hl : mat p *ᵥ incV F x = l • incV F x) : cf x i p = l := by
  rw [cf, hl, Pi.smul_apply, smul_eq_mul, mul_assoc, incV_mul_inv x hxi, mul_one]
def lP (x : Fin n → E) {i : Fin n} (hxi : x i ≠ 0) (p : lineStab σ J x) : (AE F E)ˣ where
  val := cf x i p.1
  inv := cf x i p.1⁻¹
  val_inv := by
    obtain ⟨l, hl⟩ := p.2
    rw [cf_eq x hxi _ _ hl, cf_eq x hxi _ _ (mulVec_inv_of _ _ l hl), ← Units.val_mul, mul_inv_cancel, Units.val_one]
  inv_val := by
    obtain ⟨l, hl⟩ := p.2
    rw [cf_eq x hxi _ _ hl, cf_eq x hxi _ _ (mulVec_inv_of _ _ l hl), ← Units.val_mul, inv_mul_cancel, Units.val_one]
end GlobalTheory.ConeSmallMeas


