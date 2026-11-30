-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.stMFix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:22:11.671146+00:00
-- url     : https://prove2.me/submissions/702ab822-4935-4cf1-a5b9-b0a1f63ccd1c

import Definitions.hex_03.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_L2BoundedOnSmooth
import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_82.hex_b8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MeasurableBetGm
import Definitions.hex_93.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeConv
import Definitions.hex_8f.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JPairs
import Definitions.hex_08.hex_26.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_PhiIntegrable
import Theorems.hex_17.hex_53.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_MFix_gap
import Theorems.hex_b2.hex_01.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_MFix_orbit_mem
import Theorems.hex_51.hex_1f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_MFix_phi_integrable
import Theorems.hex_5d.hex_77.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_MFix_phi_Fm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_74.hex_52.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_ae_mem_S
import Theorems.hex_0b.hex_67.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_ae_mem_of_haarOn
import Theorems.hex_10.hex_5a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_gv_inv_mul
import Theorems.hex_18.hex_d4.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_measurable_lmul_mt
import Theorems.hex_c6.hex_01.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Fold_foldS
import Theorems.hex_dc.hex_0d.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Fold_gnLower_of
import Theorems.hex_8d.hex_70.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_stBeConv
import Theorems.hex_5f.hex_91.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_stPairs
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open MeasureTheory Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
open MFix
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
theorem _root_.solution (h : UnitaryGroupStructuralFacts) : StMFix := by
  intro k r Wp _ _ _ D X hD hsq ha l hl d hd W' hWm hWeq hWint
  have : CompleteSpace Wp := FiniteDimensional.complete ℂ Wp
  have hGL := gnLower_of h
  obtain ⟨b, -, -, hfold⟩ := foldS h D hD
  refine ⟨∫ y : Mt k r, (b y : ℂ) * ((d : ℂ) * ⟪l (X.σ (Matrix.of y) X.w), W' (Matrix.of y)⟫_ℂ) ∂D.μG, fun x hx => ?_⟩
  have hφ := phi_integrable h D X d W' hWm hx (hWint x hx)
  have e1 : ∫ y : Mt k r, ((d : ℂ) * star (mc X X.w X.w (Matrix.of y))) • W' (x * Matrix.of y) ∂D.μG =
      ∫ y, phi X d W' x y ∂D.μG := by
    have hm : AEStronglyMeasurable (phi X d W' x) (D.μG.map (lmulM x)) := by
      rw [D.haarG.left x hx]; exact hφ.aestronglyMeasurable
    have e := integral_map (μ := D.μG) (φ := lmulM x) (measurable_lmul_mt x).aemeasurable hm
    rw [D.haarG.left x hx] at e
    rw [e]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have e0 : (Matrix.of (lmulM x y) : Mat k r) = x * Matrix.of y := rfl
    simp only [phi, e0]
    rw [← Matrix.mul_assoc, gv_inv_mul hx, Matrix.one_mul]
  rw [e1, (hfold _ hφ).2, ← integral_smul_const]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_of_haarOn D.haarG] with y hy
  have hu := orbit_mem hGL X ha hx
  have hv := orbit_mem hGL X ha hy
  have hI := stBeConv h k r Wp D X hD hsq _ (gap D.k_pos X ha) _ _
    (stPairs h k r Wp D X hD hsq d hd X.a X.a _ hu _ hv)
  have e2 : ∫ p, phi X d W' x (Fm p y) ∂(D.μW.prod D.μN) =
      (d : ℂ) • beOp D X (X.σ x X.w) (X.σ (Matrix.of y) X.w) (W' (Matrix.of y)) := by
    unfold beOp
    rw [ContinuousLinearMap.integral_apply hI, ← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_S D] with p hp
    exact phi_Fm D X d W' hWeq hx hy hp
  rw [e2, hl.2 _ hu _ hv]
  simp only [rk1, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]
  rw [← Complex.coe_smul, smul_smul]
end ReciprocityTheory.ChartRestriction.DS.Mult1
