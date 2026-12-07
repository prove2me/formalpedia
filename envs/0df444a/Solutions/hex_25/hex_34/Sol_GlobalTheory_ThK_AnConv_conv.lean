-- Prove2me | solution 1 for GlobalTheory.ThK.AnConv.conv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:22:44.254708+00:00
-- url     : https://prove2.me/submissions/ea7cd819-908e-47d5-bca1-6ee3f50bffb1

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_b2.hex_67.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCuspidalNeZero_8aff89994d7c1409
import Definitions.hex_cf.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualThetaConvergenceAnisotropic
import Theorems.hex_a5.hex_55.Thm_GlobalTheory_ThK_AnConv_form_eq
import Theorems.hex_3c.hex_34.Thm_GlobalTheory_ThK_AnConv_aniso_herm
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_51.hex_17.Thm_GlobalTheory_FunObj_SquareTriple_of_forall
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_4f.hex_dd.Thm_GlobalTheory_SiegelSet_Model_compact_quotient
import Theorems.hex_df.hex_65.Thm_GlobalTheory_SiegelSet_sigma_sigma
import Theorems.hex_cf.hex_97.Thm_GlobalTheory_SiegelSet_ug_eq_hr
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7a.hex_f9.Thm_GlobalTheory_SqZero_IsAway_mem_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c4.hex_d4.Thm_GlobalTheory_StepData_Level_mem_map
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_55.hex_91.Thm_GlobalTheory_ThK_Check_isPair_of_isTriple
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_63.hex_68.Thm_GlobalTheory_UnitaryVol_isHermND_map
import Theorems.hex_75.hex_31.Thm_GlobalTheory_UnitaryVol_measure_dom_lt_top
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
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
open scoped TensorProduct Classical
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open scoped Matrix
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.AnConv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.AnConv
theorem _root_.solution : GlobalTheory.Published.SiegelSetUnitary → ThetaBasic → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' → G.q = 0 → ∀ Φ' ∈ schA F (Fin a' × Fin (a + a')), G.M'.Conv om' Φ' := by
  intro hP hTB F E _ _ _ _ _ σ B a a' G X om om' hT hq Φ' hΦ' h
  have hcm := hT.base.cm
  have hσ := GlobalTheory.SiegelSet.sigma_sigma hcm

  have hV' := hT.geo.hV'
  rw [hq] at hV'
  have han := aniso_herm B hT.base G.V' hV'
  have hJ : IsHermND σ (G.V'.J.map σ) := GlobalTheory.UnitaryVol.isHermND_map hσ hT.geo.hV'

  have hW : GlobalTheory.SiegelSet.IsWittFrame σ (G.V'.J.map σ) (0 : Matrix (Fin a') (Fin 0) E) 0 :=
    ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _, fun z _ _ hz =>
      han z (by rw [form_eq hσ, hz, map_zero])⟩
  obtain ⟨C, hC, hcov⟩ := GlobalTheory.SiegelSet.Model.compact_quotient hP hcm hJ hW

  have heq : UG (cA σ) (incM F G.V'.J) = HR (AF F) σ (G.V'.J.map σ) := by
    have h := GlobalTheory.SiegelSet.ug_eq_hr (F := F) (J := G.V'.J) hσ one_ne_zero
    rw [one_smul] at h
    exact h
  let e : UA σ G.V'.J ≃* GAd σ (G.V'.J.map σ) := MulEquiv.subgroupCongr heq
  have he' : Continuous e.symm := continuous_subtype_val.subtype_mk _

  obtain ⟨hcont, hinv, -⟩ := (hTB F E σ B a' (a + a') G.V' G.W G.M' X.α (X.α / X.β) om' _ _ _ _
    (Check.isPair_of_isTriple hT).2).1 Φ' hΦ'
  have hf : Continuous fun g => theta om' Φ' g h := hcont.comp (continuous_id.prodMk continuous_const)

  obtain ⟨M, hM⟩ := (hC.image he').exists_bound_of_continuousOn hf.continuousOn
  have hbd : ∀ g, ‖theta om' Φ' g h‖ ≤ M := by
    intro g
    obtain ⟨γ, hγ, s, hs, hgs⟩ := hcov (e g)
    obtain ⟨u, -, hu⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 hγ)
    have hr : e.symm γ ∈ ratU σ G.V'.J := Subgroup.mem_subgroupOf.2 ⟨u, hu⟩
    have hg : g = e.symm γ * e.symm s := by
      rw [← map_mul, ← hgs, MulEquiv.symm_apply_apply]
    have h1 := hinv (e.symm γ) hr 1 (one_mem _) (e.symm s) h
    rw [one_mul] at h1
    rw [hg, h1]
    exact hM _ ⟨s, hs, rfl⟩
  haveI : BorelSpace (UA σ G.V'.J) := ⟨rfl⟩
  have hfin := GlobalTheory.UnitaryVol.measure_dom_lt_top F E σ B a a' G X om om' hP hT
  exact Measure.integrableOn_of_bounded (M := M) hfin.ne hf.aestronglyMeasurable
    (Filter.Eventually.of_forall hbd)
end GlobalTheory.ThK.AnConv
