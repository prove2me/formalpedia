-- Prove2me | solution 1 for GlobalTheory.ThKAdmAut.ht_transp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:34:25.354014+00:00
-- url     : https://prove2.me/submissions/6fcb42e8-af7a-465c-acbf-9a1ceb1dc9a4

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemFinPt
import Definitions.hex_83.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranspAlt
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfMemSpanImage
import Definitions.hex_84.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompFinEqZeroOfAt
import Definitions.hex_4b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneParameterSkewHermitian
import Definitions.hex_ee.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianTwistToHermitian
import Definitions.hex_bc.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeftInvariantDualStatement
import Definitions.hex_2d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelSmoothStatement
import Definitions.hex_b5.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelModerateGrowthStatement
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_58.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedRepLocalFactorFirst
import Theorems.hex_b7.hex_eb.Thm_GlobalTheory_ThKAdmAut_rank_eq
import Theorems.hex_11.hex_1d.Thm_GlobalTheory_ThKAdmAut_opNorm_le_exp
import Theorems.hex_86.hex_0d.Thm_GlobalTheory_ThKAdmAut_dOp_nonneg
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_f6.hex_1c.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_rank_eq
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_1a.hex_9a.Thm_GlobalTheory_AdelicU_htOf_eq_one
import Theorems.hex_b0.hex_86.Thm_GlobalTheory_AdelicU_mem_infPts_iff_forall
import Theorems.hex_d7.hex_5a.Thm_GlobalTheory_AdelicU_normFin_one_le
import Theorems.hex_a0.hex_fe.Thm_GlobalTheory_AdelicU_normInf_eq_opNorm
import Theorems.hex_4f.hex_f1.Thm_GlobalTheory_AdelicU_opNorm_mul_le
import Theorems.hex_3e.hex_3c.Thm_GlobalTheory_Count_Cartan_dOp_inv
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_cb.hex_3e.Thm_GlobalTheory_FrameTorus_sigma_sigma
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_df.hex_65.Thm_GlobalTheory_SiegelSet_sigma_sigma
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_1c.hex_da.Thm_GlobalTheory_ThK_FiniteLevelDerivatives_toGAd_mem_infPts
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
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
noncomputable section
open GlobalTheory GlobalTheory.ThKAdmAut
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.ThKAdm GlobalTheory.ThK.SquareIntegrability GlobalTheory.SiegelSet GlobalTheory.Orb GlobalTheory.Dec GlobalTheory.Count
open Formalism.MainNotions.S (AutInst uMat)
open scoped ContDiff NNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {d : ℕ}
  {B : Base F E} {W : Spc F E d} {L : Subgroup (UA σ W.J)} {I : AutInst} {g : ℕ} {e : I.GA →* UA σ W.J}
namespace GlobalTheory.ThKAdmAut
theorem _root_.solution (hcm : IsCMExt F E σ) (h : IsTransp B W L I g e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : I.Ginf, (ht (e (y, 1)) : ℝ) ≤ C * Real.exp (dSum I y) := by
  obtain rfl := rank_eq h
  have hσ := sigma_sigma hcm
  obtain ⟨ι, Q, Q', hQ, hfr⟩ := h.frame
  refine ⟨∏ v, max 1 ((opNorm (Q v) : ℝ) * opNorm (Q' v)), by positivity, fun y => ?_⟩
  have hfin : ∀ v, htFin F v (Formalism.UG.bc (compFin F E v) (e (y, 1)).1) = 1 := fun v => by
    have h1 := mem_infPts_iff_forall.1 (GlobalTheory.ThK.FiniteLevelDerivatives.toGAd_mem_infPts hσ W one_ne_zero (h.real y)) v
    have h2 : Formalism.UG.bc (compFin F E v) (e (y, 1)).1 = 1 := congrArg Subtype.val h1
    rw [h2]
    exact htOf_eq_one.2 ⟨normFin_one_le F v, normFin_one_le F v⟩
  have hn : ∀ (x : I.Ginf) v, (normInf F (ι v) (Formalism.UG.bc (compInf F E (ι v)) (e (x, 1)).1).1 : ℝ) ≤
      max 1 ((opNorm (Q v) : ℝ) * opNorm (Q' v)) * Real.exp (dOp (uMat (x v))) := fun x v => by
    rw [normInf_eq_opNorm hcm (B.emb (ι v))]
    have h1 : (Formalism.UG.bc (compInf F E (ι v)) (e (x, 1)).1).1.map (infEmb (B.emb (ι v))) =
        Q v * uMat (x v) * Q' v := hfr x v
    rw [h1]
    have h2 : (opNorm (Q v * uMat (x v) * Q' v) : ℝ) ≤ opNorm (Q v) * opNorm (uMat (x v)) * opNorm (Q' v) := by
      exact_mod_cast (opNorm_mul_le _ _).trans (mul_le_mul' (opNorm_mul_le _ _) le_rfl)
    refine h2.trans ?_
    rw [mul_right_comm]
    exact mul_le_mul (le_max_right _ _) (opNorm_le_exp _) (NNReal.coe_nonneg _) (by positivity)
  rw [ht, heightGL, finprod_eq_one_of_forall_eq_one hfin, mul_one, ← ι.prod_comp, dSum, Real.exp_sum,
    ← Finset.prod_mul_distrib, NNReal.coe_prod]
  refine Finset.prod_le_prod (fun _ _ => NNReal.coe_nonneg _) fun v _ => ?_
  rw [htInf, htOf, NNReal.coe_max, NNReal.coe_max]
  refine max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_exp (dOp_nonneg _))) (max_le (hn y v) ?_)
  have h3 := hn y⁻¹ v
  have h4 : dOp (uMat (y⁻¹ v)) = dOp (uMat (y v)) := by
    rw [← GlobalTheory.Count.Cartan.dOp_inv (y v).2]
    exact congrArg dOp (Matrix.coe_units_inv _)
  have h5 : e (y⁻¹, 1) = (e (y, 1))⁻¹ := by rw [← map_inv, Prod.inv_mk, inv_one]
  rw [h4, h5, Subgroup.coe_inv, map_inv] at h3
  exact h3
end GlobalTheory.ThKAdmAut
