-- Prove2me | solution 1 for GlobalTheory.ThKSoDecay.soDecayUnif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T03:06:29.818403+00:00
-- url     : https://prove2.me/submissions/fc4b9f98-91df-402a-ad5f-32b5cd0a013c

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_17.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorusUOne
import Definitions.hex_82.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSiegelDomainDecayStatement
import Definitions.hex_3b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelDomainReductionStatement
import Definitions.hex_dd.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SoDecayOfUnifStatement
import Definitions.hex_83.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzOrbitDecay
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_11.hex_33.Thm_GlobalTheory_DoubleCosetComm_InDC_theta
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_0f.hex_fb.Thm_GlobalTheory_RatWeilOp_IsOp_theta
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_b1.hex_1c.Thm_GlobalTheory_T_exists_siegel_domain_reduction
import Theorems.hex_bb.hex_5b.Thm_GlobalTheory_T_schwartz_siegel_domain_decay
import Theorems.hex_72.hex_f4.Thm_GlobalTheory_T_theta_basic_properties
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay
open GlobalTheory GlobalTheory.ThKSoDecay
namespace GlobalTheory.ThKSoDecay
theorem _root_.solution (hP : KP) : SoDecayUnif := by
  intro F E _ _ _ _ _ σ B n d X W M χX χW om r s r' s' hPair φ hφ hφS N
  obtain ⟨q, x, y, hxy, Cc, c, C0, A, hCc, hc, hcov⟩ :=
    GlobalTheory.T.exists_siegel_domain_reduction hP.siegelSetUnitary F E σ B n X r s hPair.base hPair.herm
  obtain ⟨C1, k, hC1⟩ := GlobalTheory.T.schwartz_siegel_domain_decay hP F E σ B n d X W M χX χW om r s r' s' hPair q x y hxy Cc hCc c hc φ hφ hφS (A * N)
  have hB := GlobalTheory.T.theta_basic_properties hP.base F E σ B n d X W M χX χW om r s r' s' hPair
  refine ⟨max C0 0 ^ N * C1, k, fun f g h => ?_⟩
  obtain ⟨γ, hγ, t, a, κ, ht', ha, hκ, hg, hht⟩ := hcov g
  have hΦ : pureA F f φ ∈ schA F (Fin n × Fin d) := Submodule.subset_span ⟨f, φ, hφ, rfl⟩
  have e : theta om (pureA F f φ) g h = theta om (pureA F f φ) (a * κ) h := by
    rw [← hg]
    have := (hB.1 _ hΦ).2.1 γ hγ 1 (one_mem _) g h
    rw [one_mul] at this
    exact this.symm
  have hP0 : (0 : ℝ) ≤ 1 + ∏ i, t i :=
    add_nonneg zero_le_one (Finset.prod_nonneg fun i _ => hc.le.trans (ht' i))
  have hq : (qht g : ℝ) ≤ max C0 0 * (1 + ∏ i, t i) ^ A := by
    have h1 : qht g ≤ ht (a * κ) := by
      rw [← hg]
      exact ciInf_le (OrderBot.bddBelow _) (⟨γ, hγ⟩ : ratU σ X.J)
    exact (NNReal.coe_le_coe.2 h1).trans (hht.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hP0 A)))
  have hC0 : (0 : ℝ) ≤ max C0 0 := le_max_right _ _
  calc ‖theta om (pureA F f φ) g h‖ * (qht g : ℝ) ^ N
      ≤ ‖theta om (pureA F f φ) (a * κ) h‖ * (max C0 0 * (1 + ∏ i, t i) ^ A) ^ N := by
        rw [e]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (NNReal.coe_nonneg _) hq N) (norm_nonneg _)
    _ = max C0 0 ^ N * (‖theta om (pureA F f φ) (a * κ) h‖ * (1 + ∏ i, t i) ^ (A * N)) := by
        rw [mul_pow, pow_mul]; ring
    _ ≤ max C0 0 ^ N * (C1 * semK (Fin n × Fin d) k f * (ht h : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left (hC1 f t a κ h ht' ha hκ) (pow_nonneg hC0 N)
    _ = max C0 0 ^ N * C1 * semK (Fin n × Fin d) k f * (ht h : ℝ) ^ k := by ring
end GlobalTheory.ThKSoDecay
