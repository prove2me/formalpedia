-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.dualKType_of_standardKType
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:54:28.387517+00:00
-- url     : https://prove2.me/submissions/1ba6c407-2cdf-4d9b-a4f0-48a1448c1d7d

import Definitions.hex_53.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_WeightVectorTensorEqDual
import Definitions.hex_a9.hex_c2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_K1V
import Definitions.hex_f2.hex_d5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_DualKTypeOfStandardKType
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_63.hex_81.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_HStrip_rev
import Theorems.hex_f5.hex_cd.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_rev
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_30.hex_e5.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sub
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0b.hex_ec.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_DualRepresentationReversal_K_sub
import Theorems.hex_12.hex_96.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_DualRepresentationReversal_Tf_inj
import Theorems.hex_9e.hex_f3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_DualRepresentationReversal_Tf_smul
import Theorems.hex_28.hex_c5.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_DualRepresentationReversal_casVal_rev
import Theorems.hex_d3.hex_c1.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_DualRepresentationReversal_casimir_Edd
import Theorems.hex_db.hex_8b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_DualRepresentationReversal_derived_sdd
import Theorems.hex_61.hex_55.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_DualRepresentationReversal_gapLap_rev
import Theorems.hex_c0.hex_3d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_DualRepresentationReversal_kirr_cjV
import Theorems.hex_2c.hex_e6.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_DualRepresentationReversal_list_inter
import Theorems.hex_6c.hex_0d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_DualRepresentationReversal_mem_cjV
import Theorems.hex_7a.hex_e1.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_DualRepresentationReversal_mem_genSub_Edd
import Theorems.hex_ae.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_DualRepresentationReversal_pOf_rev
import Theorems.hex_93.hex_08.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_DualRepresentationReversal_prodShift_eq
import Theorems.hex_db.hex_d6.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_DualRepresentationReversal_prodShift_rev
import Theorems.hex_b9.hex_1a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_DualRepresentationReversal_qOf_rev
import Theorems.hex_70.hex_58.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_DualRepresentationReversal_urep_sdd
import Theorems.hex_79.hex_92.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_DualRepresentationReversal_weightVector_tensor_eq_dual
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
open ComplexConjugate
open ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateHilbertSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS DualRepresentationReversal
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution (n : ℕ) (hK : LowestKTypeEulerTensorStandard n) : LowestKTypeEulerTensorDual n := by
  intro ε lam h H _ _ _ σ D E V hσ hD hV hc hVK hint hanti hgl hp hq f hf
  have hint' : ∀ a, ∃ m : ℤ, lamd lam a - ((n : ℝ) - 1) / 2 = (m : ℝ) := fun a => by
    obtain ⟨m, hm⟩ := hint (Fin.rev a)
    exact ⟨-m - ((n : ℤ) - 1), by push_cast; simp only [lamd]; linarith⟩
  have hc' : ∀ v ∈ cjV V, casimir (Edd ε E) v = (casVal (lamd lam) : ℂ) • v := fun v hv => by
    rw [← ofD_toD v, casimir_Edd, hc _ ((mem_cjV v).1 hv), casVal_rev, ofD_smul, Complex.conj_ofReal]
  have hVK' : ∀ k ∈ Kset (ε ∘ Fin.rev), ∀ v ∈ cjV V, ∃ w ∈ cjV V, (w : Cj H) = sdd σ k v :=
    fun k hk v hv => by
      obtain ⟨w, hw, hweq⟩ := hVK (sub k) (K_sub hk) (toD v) ((mem_cjV v).1 hv)
      exact ⟨ofD w, (mem_cjV _).2 hw, hweq⟩
  have hgl' := gapLap_rev hgl
  have key := hK (ε ∘ Fin.rev) (lamd lam) h (Cj H) (sdd σ) (cjSub D) (Edd ε E) (cjV V) (urep_sdd hσ)
    (derived_sdd hD) (kirr_cjV hV) hc' hVK' hint' hgl'.1 hgl' (by rwa [pOf_rev]) (by rwa [qOf_rev])
    (Tf ε f) (fun c => mem_genSub_Edd ε E V (Submodule.smul_mem _ _ (hf _)))
  have hθ : thV (lamd lam) = fun t => thVd lam (Fin.rev t) := by
    funext t; simp only [thV, thVd, lamd]
  rw [hθ, prodShift_rev] at key
  have hl := list_inter (Tfh ε) (Tf_smul ε) (eeV (Edd ε E)) (eeVd E) (fun g => (weightVector_tensor_eq_dual ε E g).symm)
    (List.ofFn (thVd lam)) f
  rw [← prodShift_eq, ← prodShift_eq] at hl
  have h2 : Tfh ε (prodShift (eeVd E) (thVd lam) f) = 0 := by rw [hl]; exact key
  exact Tf_inj ε h2
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
