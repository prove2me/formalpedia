-- Prove2me | solution 1 for GlobalTheory.BcUnique.ddc_elim_eq_zero_off_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T19:31:44.003347+00:00
-- url     : https://prove2.me/submissions/f9d97544-cc2e-48a9-897c-58b6cd13e4a3

import Mathlib
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Definitions.hex_93.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcEqOfLocalEq
import Definitions.hex_3f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcVanishesOffSupport
import Theorems.hex_26.hex_29.Thm_GlobalTheory_BcUnique_delAt_dbarAt_zero_field
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_76.hex_12.Thm_GlobalTheory_ProjVar_CxExt_induction
import Theorems.hex_67.hex_85.Thm_GlobalTheory_SecForm_DdcGerm_ddc_eq_of_eventuallyEq
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open Set MeasureTheory Filter
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.BcUnique
open scoped ContDiff Real Topology
open GlobalTheory GlobalTheory.BcUnique
namespace GlobalTheory.BcUnique
theorem _root_.solution : ∀ (M : Type) [TopologicalSpace M] (A : HolAtlas M 1) (φ : ℂ → ℝ),
    HasCompactSupport φ → ∀ x : (famAtlas A).Pt, x.pt.2 ∉ ((↑) : ℂ → OnePoint ℂ) '' tsupport φ →
      (famAtlas A).ddc ((famAtlas A).fn fun y => y.2.elim 0 φ) x = 0 := by
  intro M _ A φ hφ x hx
  have hK : IsClosed (((↑) : ℂ → OnePoint ℂ) '' tsupport φ) :=
    (hφ.isCompact.image OnePoint.continuous_coe).isClosed
  have hz : ∀ t : OnePoint ℂ, t ∉ ((↑) : ℂ → OnePoint ℂ) '' tsupport φ → (t.elim 0 φ : ℝ) = 0 := by
    intro t ht
    induction t using OnePoint.rec with
    | infty => rfl
    | coe w => exact image_eq_zero_of_notMem_tsupport (f := φ) (x := w) fun hw => ht ⟨w, hw, rfl⟩
  have hm : x.crd ∈ ((famAtlas A).e x.1.1).target := ((famAtlas A).e x.1.1).map_source x.2
  have ht : ((famAtlas A).e x.1.1).target ∈ 𝓝 x.crd := ((famAtlas A).e x.1.1).open_target.mem_nhds hm
  have hc : ContinuousAt (fun v => (((famAtlas A).e x.1.1).symm v).2) x.crd :=
    continuousAt_snd.comp (((famAtlas A).e x.1.1).continuousAt_symm hm)
  have hs : ((famAtlas A).e x.1.1).symm x.crd = x.pt := ((famAtlas A).e x.1.1).left_inv x.2
  have hev : ∀ᶠ v in 𝓝 x.crd, (((famAtlas A).e x.1.1).symm v).2 ∈ (((↑) : ℂ → OnePoint ℂ) '' tsupport φ)ᶜ :=
    hc.eventually (hK.isOpen_compl.mem_nhds (by beta_reduce; rw [hs]; exact hx))
  rw [GlobalTheory.SecForm.DdcGerm.ddc_eq_of_eventuallyEq (famAtlas A) _ x (fun _ => 0), delAt_dbarAt_zero_field, smul_zero]
  filter_upwards [ht, hev] with v hv hv'
  rw [HolAtlas.loc, dif_pos hv]
  change algebraMap ℂ _ (((((famAtlas A).e x.1.1).symm v).2.elim 0 φ : ℝ) : ℂ) = 0
  rw [hz _ hv', Complex.ofReal_zero, map_zero]
end GlobalTheory.BcUnique
