-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.tOp_isURepOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:49:42.407335+00:00
-- url     : https://prove2.me/submissions/78784b6e-50ca-4d34-b471-a36e5ed434f6

import Definitions.hex_71.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_ProdModeCharExp
import Definitions.hex_4f.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TsubValInjective
import Theorems.hex_ed.hex_2d.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_kset_mem_UJset
import Theorems.hex_75.hex_e5.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_coord_ff_basis
import Theorems.hex_91.hex_cd.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_tform_wK
import Theorems.hex_65.hex_e1.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_wK_one
import Theorems.hex_72.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_wK_mul
import Theorems.hex_8b.hex_6b.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_one_mem_Kset__598da920dd50
import Theorems.hex_55.hex_46.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_mul_mem_Kset__cab0419f12b1
import Theorems.hex_3a.hex_6c.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_tsub_inner
import Theorems.hex_19.hex_c7.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_tOp_apply
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2b.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_smul
import Theorems.hex_d2.hex_fa.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_coordH_apply
import Theorems.hex_b6.hex_4a.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_coordH_injective
import Theorems.hex_ee.hex_bd.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_ffMat_continuous
import Theorems.hex_8a.hex_9e.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_tco_wK
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
variable (hD : IsDerivedOn ε σ D E) {S : Submodule ℂ (TensorProduct ℂ D (Fock n))} [FiniteDimensional ℂ S]
  (hSK : ∀ (k : Matrix (Fin n) (Fin n) ℂ) (hk : k ∈ Kset ε), ∀ y ∈ S, wK hD hk y ∈ S)
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) :
    Formalism.MainNotions.S.IsURepOn (Formalism.REAL.Kset ε) (tOp hD hSK) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · ext x
    apply tsubVal_injective
    rw [tOp_apply hD hSK one_mem_Kset', wK_one hσ hD]
    rfl
  · intro a ha b hb
    ext x
    apply tsubVal_injective
    rw [tOp_apply hD hSK (mul_mem_Kset' ha hb), ContinuousLinearMap.comp_apply, tOp_apply hD hSK ha,
      tOp_apply hD hSK hb, wK_mul hσ hD ha hb]
    rfl
  · intro g hg v
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), tsub_inner, tsub_inner,
      tOp_apply hD hSK hg, tform_wK hσ hD hg]
  · intro v
    have hΨ : Set.EqOn (fun g => coordH (tsubVal S (tOp hD hSK g v)))
        (fun g => fun s => ∑ s', ffMat ε g s s' • σ g ((tcoef ((fockBasis n).coord s') (tsubVal S v) : D) : H))
        (Formalism.REAL.Kset ε) := by
      intro g hg
      have hg' : g ∈ Kset ε := hg
      funext s
      simp only
      rw [tOp_apply hD hSK hg', coordH_apply, tco_wK, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [coord_ff_basis]
      rfl
    have hc : ContinuousOn (fun g => coordH (tsubVal S (tOp hD hSK g v))) (Formalism.REAL.Kset ε) := by
      refine ContinuousOn.congr ?_ hΨ
      refine continuousOn_pi.2 fun s => continuousOn_finsetSum _ fun s' _ => ?_
      exact (ffMat_continuous s s').continuousOn.smul
        ((hσ.2.2 _).mono fun g hg => kset_mem_UJset hg)
    have hinj : Function.Injective (coordH ∘ₗ tsubVal S) := coordH_injective.comp tsubVal_injective
    let e := LinearEquiv.ofInjective _ hinj
    have hcont : Continuous e.symm := LinearMap.continuous_of_finiteDimensional e.symm.toLinearMap
    have hfe : (fun g => tOp hD hSK g v) =
        fun g => e.symm ⟨(coordH ∘ₗ tsubVal S) (tOp hD hSK g v), LinearMap.mem_range_self _ _⟩ := by
      funext g
      refine (e.symm_apply_apply (tOp hD hSK g v)).symm.trans ?_
      congr 1
    rw [hfe, continuousOn_iff_continuous_restrict]
    exact hcont.comp ((continuousOn_iff_continuous_restrict.1 hc).subtype_mk _)
end ReciprocityTheory.ChartRestriction.DS.TRGap
