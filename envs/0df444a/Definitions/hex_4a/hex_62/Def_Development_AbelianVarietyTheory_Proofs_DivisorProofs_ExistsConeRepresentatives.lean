-- Prove2me | Definitions.hex_4a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConeRepresentatives
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConeRepresentatives
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:33:35.569049+00:00
-- url     : https://prove2.me/theorems/4a62f47a-4ca4-5684-a226-25d0fa41ccb4
-- title:
--   Exists Cone Representatives
-- statement:
--   Definitions and structural lemmas for Exists Cone Representatives, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConeRepresentatives.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_b5.hex_2a.Thm_GlobalTheory_Mem_VolExists_mat_mul
import Theorems.hex_2c.hex_57.Thm_GlobalTheory_Mem_VolExists_mat_one
import Theorems.hex_2d.hex_fc.Thm_GlobalTheory_VolPairExists_mat_mul
import Theorems.hex_34.hex_e4.Thm_GlobalTheory_VolPairExists_mat_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one


set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.ConeSmallCTReps
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
theorem mat_mul (a b : UA σ J) : mat (a * b) = mat a * mat b := rfl
theorem mat_one : mat (1 : UA σ J) = 1 := rfl
theorem mat_inv_mul (a : UA σ J) : mat a⁻¹ * mat a = 1 := by
  rw [← mat_mul, inv_mul_cancel, mat_one]
def Rel (v : Fin n → AE F E) (a b : UA σ J) : Prop := ∃ l : (AE F E)ˣ, mat (a * b⁻¹) *ᵥ v = l.1 • v
theorem rel_refl (v : Fin n → AE F E) (a : UA σ J) : Rel v a a :=
  ⟨1, by rw [mul_inv_cancel, mat_one, Matrix.one_mulVec, Units.val_one, one_smul]⟩
theorem rel_symm (v : Fin n → AE F E) {a b : UA σ J} (h : Rel v a b) : Rel v b a := by
  obtain ⟨l, hl⟩ := h
  refine ⟨l⁻¹, ?_⟩
  have hi : b * a⁻¹ = (a * b⁻¹)⁻¹ := by group
  have key : mat (b * a⁻¹) *ᵥ (mat (a * b⁻¹) *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, hi, mat_inv_mul, Matrix.one_mulVec]
  rw [hl, Matrix.mulVec_smul] at key
  calc mat (b * a⁻¹) *ᵥ v = (l⁻¹).1 • (l.1 • mat (b * a⁻¹) *ᵥ v) := by
        rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    _ = (l⁻¹).1 • v := by rw [key]
theorem rel_trans (v : Fin n → AE F E) {a b c : UA σ J} (h₁ : Rel v a b) (h₂ : Rel v b c) : Rel v a c := by
  obtain ⟨l, hl⟩ := h₁
  obtain ⟨m, hm⟩ := h₂
  refine ⟨l * m, ?_⟩
  have hs : a * c⁻¹ = (a * b⁻¹) * (b * c⁻¹) := by group
  rw [hs, mat_mul, ← Matrix.mulVec_mulVec, hm, Matrix.mulVec_smul, hl, smul_smul, Units.val_mul, mul_comm]
def setoidRat (v : Fin n → AE F E) : Setoid (ratU σ J) where
  r a b := Rel v a.1 b.1
  iseqv := ⟨fun a => rel_refl v a.1, fun h => rel_symm v h, fun h₁ h₂ => rel_trans v h₁ h₂⟩
end GlobalTheory.ConeSmallCTReps


