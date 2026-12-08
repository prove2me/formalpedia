-- Prove2me | solution 1 for GlobalTheory.ThK.DescB.GenGrowth.growth_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T01:20:57.91541+00:00
-- url     : https://prove2.me/submissions/fe7e1a5c-8b30-41fb-81ba-448c8f99c44e

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_c3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevSplitOf
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_b7.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviIsoPlaneUnique
import Definitions.hex_a6.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAdelicHeightWittEmbeddingLeConstMul
import Definitions.hex_39.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPlaneConstantTermGrowth
import Theorems.hex_64.hex_4f.Thm_GlobalTheory_ThK_DescB_GenGrowth_isRealLine_conj
import Theorems.hex_c5.hex_e0.Thm_GlobalTheory_ThK_DescB_GenGrowth_isRealLine_block
import Theorems.hex_f5.hex_4d.Thm_GlobalTheory_ThK_DescB_GenGrowth_foldr_lineDer_hom
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_0a.hex_07.Thm_GlobalTheory_AdelicU_height_mul_le
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_EmbHeight_exists_heightGL_aff_le
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a6.hex_f3.Thm_GlobalTheory_SmoothForms_HeightCoset_height_mul_le
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.DescB.GenGrowth
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.DescB.GenGrowth
theorem _root_.solution (h : IsCMExt F E σ) {n n₁ : ℕ} {J : Matrix (Fin n) (Fin n) E} {J₁ : Matrix (Fin n₁) (Fin n₁) E}
    {ι : Matrix (Fin n) (Fin n₁) E} {π : Matrix (Fin n₁) (Fin n) E} (h1 : π * ι = 1)
    (h2 : (ι.map σ)ᵀ * J = J₁ * π) (h3 : J * ι = (π.map σ)ᵀ * J₁) (M : GAd σ J₁ →* GAd σ J)
    (hM : ∀ x, (matHom _ σ J (M x)).1 = adMat F (1 - ι * π) + adMat F ι * (matHom _ σ J₁ x).1 * adMat F π)
    (a : GAd σ J) {f : GAd σ J → ℂ} {N : ℕ} (hN : ∀ l : List (ℝ → GAd σ J), (∀ γ ∈ l, IsRealLine σ J γ) →
      ∃ C : ℝ, ∀ g, ‖l.foldr lineDer f g‖ ≤ C * (height σ J g : ℝ) ^ N)
    (l : List (ℝ → GAd σ J₁)) (hl : ∀ γ ∈ l, IsRealLine σ J₁ γ) :
    ∃ C : ℝ, ∀ x, ‖l.foldr lineDer (fun x => f (M x * a)) x‖ ≤ C * (height σ J₁ x : ℝ) ^ N := by
  obtain ⟨K, hK⟩ := GlobalTheory.EmbHeight.exists_heightGL_aff_le F (adMat F (1 - ι * π)) (adMat F ι) (adMat F π)
  have hK' : ∀ x, height σ J (M x) ≤ K * height σ J₁ x := fun x =>
    hK _ _ (hM x) (by rw [← map_inv, ← map_inv, ← map_inv]; exact hM x⁻¹)
  obtain ⟨C, hC⟩ := hN (l.map fun γ t => a⁻¹ * M (γ t) * a) (by
    intro γ' hγ'
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hγ'
    exact isRealLine_conj h (isRealLine_block h h1 h2 h3 M hM (hl γ hγ)) a)
  refine ⟨max C 0 * ((K : ℝ) * (height σ J a : ℝ)) ^ N, fun x => ?_⟩
  rw [foldr_lineDer_hom M a f l]
  have hh : (height σ J (M x * a) : ℝ) ≤ ((K : ℝ) * (height σ J a : ℝ)) * (height σ J₁ x : ℝ) := by
    have := (height_mul_le σ J (M x) a).trans (mul_le_mul' (hK' x) le_rfl)
    rw [mul_right_comm] at this
    exact_mod_cast this
  have h0 : (0 : ℝ) ≤ (height σ J (M x * a) : ℝ) := by positivity
  refine (hC _).trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg h0 N)).trans ?_)
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hh N) (le_max_right _ _)
end GlobalTheory.ThK.DescB.GenGrowth
