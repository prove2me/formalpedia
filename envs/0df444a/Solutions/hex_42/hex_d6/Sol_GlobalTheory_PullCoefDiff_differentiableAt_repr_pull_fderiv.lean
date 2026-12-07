-- Prove2me | solution 1 for GlobalTheory.PullCoefDiff.differentiableAt_repr_pull_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T19:25:20.400121+00:00
-- url     : https://prove2.me/submissions/9c8a7e0a-6e32-4161-93ae-a55e98a1ffdf

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_08.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtPullbackForm
import Theorems.hex_7a.hex_ec.Thm_GlobalTheory_PullCoefDiff_differentiableAt_repr_pull
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SCV_contDiffAt_of_differentiableOn
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Set Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open GlobalTheory.CxForm
open scoped ComplexConjugate ContDiff
open GlobalTheory GlobalTheory.PullCoefDiff
namespace GlobalTheory.PullCoefDiff
theorem _root_.solution : ∀ {n m : ℕ} {φ : V n → V m} {U : Set (V n)}, IsOpen U →
    DifferentiableOn ℂ φ U → ∀ {v : V n}, v ∈ U → ∀ (θ : Alt m) (S : Finset (Fin (n + n))),
    DifferentiableAt ℝ (fun x => (bas n).repr (pull (fderiv ℂ φ x) θ) S) v := by
  intro n m φ U hU hφ v hv θ S
  refine differentiableAt_repr_pull (fun b a => ?_) θ S
  have h₁ : ContDiffAt ℂ 2 φ v := GlobalTheory.SCV.contDiffAt_of_differentiableOn hφ (hU.mem_nhds hv) 2
  have h₂ : DifferentiableAt ℂ (fderiv ℂ φ) v :=
    (h₁.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h₃ : DifferentiableAt ℂ (fun x => fderiv ℂ φ x (coordVec b)) v := h₂.clm_apply (differentiableAt_const _)
  have h₄ : DifferentiableAt ℂ (fun x => fderiv ℂ φ x (coordVec b) a) v :=
    (EuclideanSpace.proj (𝕜 := ℂ) a).differentiableAt.comp v h₃
  exact h₄.restrictScalars ℝ
end GlobalTheory.PullCoefDiff
