-- Prove2me | Definitions.hex_9c.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPlaneConstantTermModerate
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPlaneConstantTermModerate
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-07T21:04:50.243956+00:00
-- url     : https://prove2.me/theorems/9c91c537-fc87-52c6-b8a9-2e55a2031438
-- title:
--   Isotropic Plane Constant Term Moderate
-- statement:
--   Definitions and structural lemmas for Isotropic Plane Constant Term Moderate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicPlaneConstantTermModerate.lean

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_c3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevSplitOf
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_1f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanLevelSubgroupClosedMul
import Definitions.hex_1a.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanUnitaryApproximation
import Definitions.hex_93.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLevi
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_f8.hex_e6.Thm_GlobalTheory_kInf_one_mul_commute_finPt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ContDiff
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
open GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
noncomputable section
namespace GlobalTheory.ThK.DescB.GenKFin
section Local
open Matrix
variable {R : Type} [CommRing R] {n m : ℕ}
end Local
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem inv_mem_kInf {n : ℕ} {Y : Spc F E n} (τ : ∀ w : InfinitePlace F, EmbOver E w) {k : UA σ Y.J}
    (hk : k ∈ KInf σ Y τ) : k⁻¹ ∈ KInf σ Y τ := by
  have hinv : mat k⁻¹ * mat k = 1 := Units.inv_mul k.1
  have hinv' : mat k * mat k⁻¹ = 1 := Units.mul_inv k.1
  refine ⟨fun u hu => ?_, fun w => ?_⟩
  · have e : mat k⁻¹ - 1 = -(mat k⁻¹ * (mat k - 1)) := by
      rw [Matrix.mul_sub, hinv, Matrix.mul_one, neg_sub]
    rw [e, smul_neg, ← Matrix.mul_smul, hk.1 u hu, Matrix.mul_zero, neg_zero]
  · have h1 : (mat k⁻¹).map (piInf (τ w)) * (mat k).map (piInf (τ w)) = 1 := by
      rw [← Matrix.map_mul, hinv, Matrix.map_one _ (map_zero _) (map_one _)]
    have h2 : (mat k).map (piInf (τ w)) * (mat k⁻¹).map (piInf (τ w)) = 1 := by
      rw [← Matrix.map_mul, hinv', Matrix.map_one _ (map_zero _) (map_one _)]
    have h3 := (hk.2 w).eq
    show (mat k⁻¹).map (piInf (τ w)) * Y.θ w = Y.θ w * (mat k⁻¹).map (piInf (τ w))
    calc (mat k⁻¹).map (piInf (τ w)) * Y.θ w
        = (mat k⁻¹).map (piInf (τ w)) * (Y.θ w * (mat k).map (piInf (τ w))) * (mat k⁻¹).map (piInf (τ w)) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc (Y.θ w), h2, Matrix.mul_one]
      _ = Y.θ w * (mat k⁻¹).map (piInf (τ w)) := by
          rw [← h3, ← Matrix.mul_assoc, h1, Matrix.one_mul]
variable (σ) in

def kInfGrp {n : ℕ} (Y : Spc F E n) (τ : ∀ w : InfinitePlace F, EmbOver E w) : Subgroup (UA σ Y.J) where
  carrier := KInf σ Y τ
  one_mem' := (GlobalTheory.kInf_one_mul_commute_finPt F E σ n Y τ).1
  mul_mem' := fun ha hb => (GlobalTheory.kInf_one_mul_commute_finPt F E σ n Y τ).2.1 _ ha _ hb
  inv_mem' := fun ha => inv_mem_kInf τ ha
end GlobalTheory.ThK.DescB.GenKFin
end


