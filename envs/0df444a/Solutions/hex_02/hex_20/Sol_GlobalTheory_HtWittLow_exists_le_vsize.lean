-- Prove2me | solution 1 for GlobalTheory.HtWittLow.exists_le_vsize
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T03:59:26.496483+00:00
-- url     : https://prove2.me/submissions/6db71065-0d38-4edf-855e-7a4f81d1d689

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_dc.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittAnisotropicGroupNormalizesFlagUnipotent
import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Definitions.hex_57.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryQuotientHeightLeOfNoShortVectorStatement
import Definitions.hex_4e.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeAdelicVectorSizeProductMulUnitaryQuotientHeighStatement
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_77.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryQuotientHeightWittLeviLePowOfBoundedUnipo
import Theorems.hex_09.hex_3d.Thm_GlobalTheory_HtWittLow_minor_unip
import Theorems.hex_58.hex_27.Thm_GlobalTheory_HtWittLow_exists_vsize_minor_le
import Theorems.hex_4f.hex_97.Thm_GlobalTheory_HtWittLow_exists_rat_minor
import Theorems.hex_08.hex_5b.Thm_Formalism_BasicNotions_DV_exists_blocks
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_97.hex_dd.Thm_GlobalTheory_BesselChar_mt_mul_inv
import Theorems.hex_11.hex_08.Thm_GlobalTheory_BesselChar_mt_one
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_cc.hex_0c.Thm_GlobalTheory_BesselCompare_mt_one
import Theorems.hex_1a.hex_2e.Thm_GlobalTheory_Grow_exists_height_le_two_mul_quotHeight
import Theorems.hex_47.hex_40.Thm_GlobalTheory_HtOrth_vsize_nonneg
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_3e.hex_c9.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_anisotropicEmbedding_inclAnisotropic
import Theorems.hex_c0.hex_6f.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_anisotropicEmbedding_inclX
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul
import Theorems.hex_70.hex_fb.Thm_GlobalTheory_MixModel_mt_mul_inv
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_71.hex_8d.Thm_GlobalTheory_MixPer_exists_blocks
import Theorems.hex_e6.hex_d4.Thm_GlobalTheory_SeenSize_mt_mul
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.mt_one



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HtWittLow
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.UG IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.AdelicU GlobalTheory.HtOrth Filter
open scoped TensorProduct NNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
namespace GlobalTheory.HtWittLow
theorem _root_.solution (hP : ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ (g : GA D S) (ξ : Fin S.rank → D.host.E), ξ ≠ 0 →
      c ≤ vsize (seen S g ξ) * quotHeight S g ^ N) :
    ∃ c C : ℝ, 0 < c ∧ ∀ n ∈ flagN d, ∀ (h : GA D S₀) (η : Fin S₀.rank → D.host.E), η ≠ 0 →
      c ≤ C * quotHeight S (n * d.emb0 h) ^ (ρ + 1) * vsize (seen S₀ h η) := by
  obtain ⟨c, N, hc, hP⟩ := hP
  obtain ⟨C, hC⟩ := exists_vsize_minor_le d.jX d.j0
  refine ⟨c, max C 0 * 2 ^ (ρ + 1), hc, fun n hn h η hη => ?_⟩
  obtain ⟨γ, hγ, hle⟩ := exists_height_le_two_mul_quotHeight S (n * d.emb0 h)
  obtain ⟨r, Δ, hΔ, e1⟩ := exists_rat_minor d hγ hη
  obtain ⟨T, b, hT, h1, h2⟩ := exists_blocks d hn
  have hl : 0 < S.rank := Fin.pos (r (.inr ()))
  have e2 : mt S (d.emb0 h) ⬝ fromCols d.jX (replicateCol Unit (d.j0 *ᵥ seen S₀ h η)) =
      fromCols d.jX (replicateCol Unit (d.j0 *ᵥ fun i => incA D (η i))) := by
    rw [mul_fromCols, d.wittDecomp_anisotropicEmbedding_inclX, ← replicateCol_mulVec, mulVec_mulVec, d.wittDecomp_anisotropicEmbedding_inclAnisotropic, seen, mulVec_mulVec, Matrix.mul_assoc,
      GlobalTheory.BesselChar.mt_mul_inv, Matrix.mul_one]
  have h3 := hC (matHom S (γ * (n * d.emb0 h))) (seen S₀ h η) r (incA D Δ) ((Ne.isUnit hΔ).map _) (by
    rw [e1, ← minor_unip (mt S γ) (mt S n) d.jX d.j0 T b hT h1 h2, ← e2, ← Matrix.mul_assoc,
      ← GlobalTheory.BesselChar.mt_mul, ← GlobalTheory.BesselChar.mt_mul, mul_assoc]
    rfl) S.rank hl
  have h4 := hP 1 (fun _ => Δ) fun h0 => hΔ (congrFun h0 ⟨0, hl⟩)
  rw [quotHeight_of_mem S (one_mem _), one_pow, mul_one, seen, inv_one, GlobalTheory.BesselChar.mt_one, one_mulVec] at h4
  have hv := vsize_nonneg (seen S₀ h η)
  have hp := height_pos S (γ * (n * d.emb0 h))
  change _ ≤ C * height S (γ * (n * d.emb0 h)) ^ (ρ + 1) * _ at h3
  calc c ≤ _ := h4.trans h3
    _ ≤ max C 0 * (2 * quotHeight S (n * d.emb0 h)) ^ (ρ + 1) * vsize (seen S₀ h η) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hp.le hle _) (pow_nonneg hp.le _)
        (le_max_right _ _)) hv
    _ = _ := by ring
end GlobalTheory.HtWittLow
