-- Prove2me | solution 1 for GlobalTheory.PlaneDec.point_dec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:20:29.689162+00:00
-- url     : https://prove2.me/submissions/588dc7fc-fd36-4ae7-ae6b-3def26c424e0

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DOpMemDStep
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_ce.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSkewAdaptedDecomposition
import Theorems.hex_ba.hex_ec.Thm_GlobalTheory_PlaneDec_one_eq_A
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.ThK.EvAt0.PolD GlobalTheory.ArchUniq GlobalTheory.ArchUniq.Coord
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open Classical
noncomputable section
open GlobalTheory GlobalTheory.PlaneDec
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.PlaneDec
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d n₁ d₁ : ℕ) (X : Spc F E n) (W : Spc F E d) (X₁ : Spc F E n₁) (W₁ : Spc F E d₁) (H : Plane E n n₁) (H' : Plane E d d₁)
    (r s r' s' i₀ i₁ j₀ j₁ : ℕ), X.IsHerm σ B r s → W.IsSkew σ B r' s' → H.IsAdapted σ B X X₁ i₀ i₁ → H'.IsAdapted σ B W W₁ j₀ j₁ →
    ∀ u : Matrix (Fin n) (Fin d) (AE F E), ∃ (y y' : Fin n → AE F E) (z z' : Fin d₁ → AE F E) (x : Matrix (Fin n₁) (Fin d₁) (AE F E)),
      u = Matrix.vecMulVec y (incV F H'.x) + Matrix.vecMulVec (incV F H.x) (incM F H'.ι *ᵥ z) + incM F H.ι * x * (incM F H'.ι)ᵀ +
        (Matrix.vecMulVec y' (incV F H'.y) + Matrix.vecMulVec (incV F H.y) (incM F H'.ι *ᵥ z')) := by
  intro F E _ _ _ _ _ σ B n d n₁ d₁ X W X₁ W₁ H H' r s r' s' i₀ i₁ j₀ j₁ hX hW hH hH' u
  obtain ⟨a, b, C, hC⟩ := one_eq_A (F := F) hX.lat hH
  obtain ⟨a', b', C', hC'⟩ := one_eq_A (F := F) hW.lat hH'
  have hT : (1 : Matrix (Fin d) (Fin d) (AE F E)) =
      Matrix.vecMulVec a' (incV F H'.x) + C'ᵀ * (incM F H'.ι)ᵀ + Matrix.vecMulVec b' (incV F H'.y) := by
    rw [← Matrix.transpose_one, hC', Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_vecMulVec, Matrix.transpose_vecMulVec]
  set M := u * C'ᵀ with hM
  have hMd : M = Matrix.vecMulVec (incV F H.x) (a ᵥ* M) + incM F H.ι * (C * M) + Matrix.vecMulVec (incV F H.y) (b ᵥ* M) := by
    conv_lhs => rw [← Matrix.one_mul M, hC]
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul, Matrix.mul_assoc]
  refine ⟨u *ᵥ a', u *ᵥ b', a ᵥ* M, b ᵥ* M, C * M, ?_⟩
  have hu : u = Matrix.vecMulVec (u *ᵥ a') (incV F H'.x) + M * (incM F H'.ι)ᵀ + Matrix.vecMulVec (u *ᵥ b') (incV F H'.y) := by
    conv_lhs => rw [← Matrix.mul_one u, hT]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec, hM, Matrix.mul_assoc]
  have hm2 : M * (incM F H'.ι)ᵀ = Matrix.vecMulVec (incV F H.x) (incM F H'.ι *ᵥ (a ᵥ* M)) +
      incM F H.ι * (C * M) * (incM F H'.ι)ᵀ + Matrix.vecMulVec (incV F H.y) (incM F H'.ι *ᵥ (b ᵥ* M)) := by
    conv_lhs => rw [hMd]
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul, Matrix.vecMul_transpose,
      Matrix.vecMul_transpose]
  rw [hm2] at hu
  refine hu.trans ?_
  abel
end GlobalTheory.PlaneDec
