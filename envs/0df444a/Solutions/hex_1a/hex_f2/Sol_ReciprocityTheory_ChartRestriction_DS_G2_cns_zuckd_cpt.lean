-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.G2.cns_zuckd_cpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:32:32.033534+00:00
-- url     : https://prove2.me/submissions/1677666d-2291-4b6a-b0c3-b4d62d238c80

import Definitions.hex_76.hex_04.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_ConsumerC
import Definitions.hex_d3.hex_9a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_ConsumerA
import Definitions.hex_12.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PuniqSmoothAddSmul
import Definitions.hex_8d.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Compact
import Definitions.hex_97.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExpInPPosDef
import Definitions.hex_57.hex_39.Def_Formalism_PeriodIntegrals_ZuckTensor
import Definitions.hex_8b.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_StdGap
import Definitions.hex_c5.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_AnyDec
import Definitions.hex_9f.hex_ff.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_DataGenSubIrred
import Definitions.hex_5c.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_HasGelfandCharSigLam
import Definitions.hex_63.hex_04.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_ConsumerD
import Theorems.hex_97.hex_15.Thm_ReciprocityTheory_ChartRestriction_DS_G2_cns_shift_int
import Theorems.hex_a6.hex_1c.Thm_ReciprocityTheory_ChartRestriction_DS_G2_cns_lowK_shiftVd
import Theorems.hex_b1.hex_5b.Thm_ReciprocityTheory_ChartRestriction_DS_G2_cns_hc_of_dom
import Theorems.hex_35.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_G2_cns_dom_of_hc
import Theorems.hex_15.hex_7a.Thm_ReciprocityTheory_ChartRestriction_DS_G2_cns_kfin_fd
import Theorems.hex_04.hex_45.Thm_ReciprocityTheory_ChartRestriction_DS_G2_cns_orth_sum
import Theorems.hex_9d.hex_8d.Thm_ReciprocityTheory_ChartRestriction_DS_G2_cns_key_dual
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_1e.hex_6e.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_extendedWeightWeylDimension_pieriDual
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_83.hex_4b.Thm_ReciprocityTheory_ChartRestriction_DS_G2_cns_coefVd
import Theorems.hex_e3.hex_75.Thm_ReciprocityTheory_ChartRestriction_DS_G2_cns_expandVd
import Theorems.hex_bc.hex_6d.Thm_ReciprocityTheory_ChartRestriction_DS_G2_cns_shift_inj
import Theorems.hex_36.hex_44.Thm_ReciprocityTheory_ChartRestriction_DS_HW_continuous_rhoDual
import Theorems.hex_89.hex_0c.Thm_ReciprocityTheory_ChartRestriction_DS_HW_dualD_units
import Theorems.hex_b7.hex_c8.Thm_ReciprocityTheory_ChartRestriction_DS_HW_dualWt_injective
import Theorems.hex_6a.hex_26.Thm_ReciprocityTheory_ChartRestriction_DS_HW_hasDeriv_rhoDual
import Theorems.hex_2b.hex_9f.Thm_ReciprocityTheory_ChartRestriction_DS_HW_kType_exists
import Theorems.hex_0d.hex_a8.Thm_ReciprocityTheory_ChartRestriction_DS_HW_pieriDual
import Theorems.hex_3f.hex_5b.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensOp_apply
import Theorems.hex_0b.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensTau_coe
import Theorems.hex_36.hex_4b.Thm_ReciprocityTheory_ChartRestriction_DS_S7_exists_toMK
import Theorems.hex_b5.hex_8c.Thm_ReciprocityTheory_ChartRestriction_DS_cmpt_eps_eq
import Theorems.hex_19.hex_d6.Thm_ReciprocityTheory_ChartRestriction_DS_cmpt_inUJ_Kset
import Theorems.hex_65.hex_23.Thm_ReciprocityTheory_ChartRestriction_DS_cns_cpt_dec
import Theorems.hex_7f.hex_10.Thm_ReciprocityTheory_ChartRestriction_DS_cns_kt_weight_eq
import Theorems.hex_1e.hex_8c.Thm_ReciprocityTheory_ChartRestriction_DS_compact_isDS_unique
import Theorems.hex_2d.hex_fc.Thm_ReciprocityTheory_ChartRestriction_DS_isDS_compact
import Theorems.hex_b8.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_prFst_apply
import Theorems.hex_93.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_prSnd_apply
import Theorems.hex_82.hex_a2.Thm_ReciprocityTheory_ChartRestriction_DS_puniq_isKTypeOf_map
import Theorems.hex_86.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_puniq_kset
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
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.HW.tensOp_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.HW.tensTau_coe
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prFst_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prSnd_apply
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.G2
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.G2
theorem _root_.solution {ε : Fin n → Bool} (hpq : pOf ε = 0 ∨ qOf ε = 0) {μ : Fin n → ℝ} {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
    (hμ : PI.UpqRep.IsHCParam μ) (hd : PI.UpqRep.IsDS ε μ σ) :
    ∃ X : PI.ZuckTensor.TensorDSd n ε μ H σ, ∀ s, s ∈ X.Sm ↔ PI.UpqRep.IsHCParam (μ - Pi.single s 1) := by
  classical
  have he := cmpt_eps_eq hpq
  have hμ' : S7.IsHCParam μ := hμ
  obtain ⟨T⟩ := HW.kType_exists ε μ hμ'
  obtain ⟨-, -, U0, hU0⟩ := compact_isDS_unique hpq hμ' hd T
  haveI : FiniteDimensional ℂ H := LinearEquiv.finiteDimensional U0.toLinearEquiv
  have hdat : ∀ s, ∃ lam' : Fin n → ℝ, ∃ T' : S7.KType ε (lowK ε lam'),
      ∃ σ' : Matrix (Fin n) (Fin n) ℂ → (T'.V →L[ℂ] T'.V), S7.IsHCParam lam' ∧ Formalism.MainNotions.S.IsDS ε lam' σ' ∧
        (∀ k, σ' (S7.toMK k) = T'.op k) ∧ (S7.IsHCParam (shiftF true μ s) → lam' = shiftF true μ s) := by
    intro s
    by_cases hs : S7.IsHCParam (shiftF true μ s)
    · obtain ⟨T'⟩ := HW.kType_exists ε _ hs
      obtain ⟨σ', h1, -, h3⟩ := isDS_compact hpq hs T'
      exact ⟨_, T', σ', hs, h1, h3, fun _ => rfl⟩
    · obtain ⟨σ', h1, -, h3⟩ := isDS_compact hpq hμ' T
      exact ⟨μ, T, σ', hμ', h1, h3, fun h => absurd h hs⟩
  choose lamS Ts σs hHC hDS hσT hsh using hdat
  obtain ⟨hP1, hP2, hP3⟩ := HW.pieriDual n ε (lowK ε μ) T
  rw [← HW.dualD_units] at hP1 hP2 hP3
  have hSm : ∀ s, s ∈ univ.filter (fun s => S7.IsHCParam (shiftF true μ s)) ↔
      HW.KDom ε (lowK ε μ + HW.dualWt n s) := by
    intro s
    rw [mem_filter, ← cns_lowK_shiftVd]
    exact ⟨fun h => cns_dom_of_hc h.2, fun h => ⟨mem_univ _, cns_hc_of_dom he (cns_shift_int true hμ' s) h⟩⟩
  have hΛs : ∀ s ∈ univ.filter (fun s => S7.IsHCParam (shiftF true μ s)),
      lowK ε (lamS s) = lowK ε μ + HW.dualWt n s := fun s hs => by
    rw [hsh s (mem_filter.1 hs).2, cns_lowK_shiftVd]
  obtain ⟨j, hjI, hjE, hjO, hjS⟩ := cns_cpt_dec T (HW.rhoDual ε) HW.dualD (HW.continuous_rhoDual ε)
    (HW.hasDeriv_rhoDual ε) (HW.dualWt n) HW.dualWt_injective hP1 hP2 hP3 _ hSm (fun s => lowK ε (lamS s)) hΛs Ts
  refine ⟨{ Sm := univ.filter (fun s => S7.IsHCParam (shiftF true μ s))
            Hs := fun s => (Ts s).V
            σs := σs
            ds := ?_, inequiv := ?_, toSum := ?_, ofSum := ?_ }, ?_⟩
  · intro s hs
    have hs' := (mem_filter.1 hs).2
    refine ⟨hs', ?_⟩
    have e : (μ - Pi.single s 1) = lamS s := (hsh s hs').symm
    rw [e]
    exact hDS s
  · rintro s hs s' hs' hne ⟨V, hV⟩
    apply hne
    obtain ⟨S, hS⟩ := (hDS s).2.2.2.2.2.1
    have h1 := puniq_isKTypeOf_map V (fun g hg x => hV g (puniq_kset hg) x) hS
    obtain ⟨S', hS'⟩ := (hDS s').2.2.2.2.2.1
    have htop := (compact_isDS_unique hpq (hHC s') (hDS s') (Ts s')).2.1 S' hS'
    rw [htop] at hS'
    have e := cns_kt_weight_eq h1 hS'
    have e2 : lamS s = lamS s' := by
      funext a
      have := congrFun e a
      simp only [Formalism.QuantumDeterminants.lowK, PI.UpqRep.lowK, lowK, Pi.add_apply, Pi.sub_apply] at this
      linarith
    rw [hsh s (mem_filter.1 hs).2, hsh s' (mem_filter.1 hs').2] at e2
    exact cns_shift_inj true μ e2
  · intro v w x y hv hw
    obtain ⟨a, ha⟩ := hjS (WithLp.toLp 2 (fun d => star (y d) • U0.symm v))
    obtain ⟨b, hb⟩ := hjS (WithLp.toLp 2 (fun c => star (x c) • U0.symm w))
    refine ⟨{s // s ∈ univ.filter (fun s => S7.IsHCParam (shiftF true μ s))}, Finset.Subtype.fintype _, fun i => i.1,
      fun i => a i.1, fun i => b i.1, fun i => ⟨i.2, cns_kfin_fd _ _, cns_kfin_fd _ _⟩, fun g hg => ?_⟩
    obtain ⟨k, rfl⟩ := S7.exists_toMK (cmpt_inUJ_Kset he hg)
    simp only [hσT]
    rw [← U0.apply_symm_apply v, ← U0.apply_symm_apply w, ← hU0, LinearIsometryEquiv.inner_map_map,
      cns_coefVd (fun _ => T.op k) (S7.toMK k) (U0.symm v) (U0.symm w) x y]
    have h1 := cns_key_dual T k (WithLp.toLp 2 (fun d => star (y d) • U0.symm v))
      (WithLp.toLp 2 (fun c => star (x c) • U0.symm w))
    simp only [PiLp.toLp_apply] at h1
    rw [← h1, ha, hb, map_sum,
      show (∑ s ∈ univ.filter (fun s => S7.IsHCParam (shiftF true μ s)), HW.tensOp T (HW.rhoDual ε) k (j s (a s))) =
        ∑ s ∈ univ.filter (fun s => S7.IsHCParam (shiftF true μ s)), j s ((Ts s).op k (a s)) from
        Finset.sum_congr rfl fun s hs => (hjE s hs k (a s)).symm,
      cns_orth_sum _ j hjI hjO b (fun s => (Ts s).op k (a s)), ← Finset.sum_coe_sort]
    all_goals rfl
  · intro s hs v w hv hw
    refine ⟨Fin n × Fin n, inferInstance, fun p => U0 ((j s v) p.2), fun p => U0 ((j s w) p.1),
      fun p => Pi.single p.1 1, fun p => Pi.single p.2 1, fun p => ⟨cns_kfin_fd _ _, cns_kfin_fd _ _⟩,
      fun g hg => ?_⟩
    obtain ⟨k, rfl⟩ := S7.exists_toMK (cmpt_inUJ_Kset he hg)
    dsimp only
    rw [hσT, ← hjI s hs, hjE s hs, cns_key_dual, cns_expandVd]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← hU0, LinearIsometryEquiv.inner_map_map]
  · intro s
    exact ⟨fun hs => (mem_filter.1 hs).2, fun hs => mem_filter.2 ⟨mem_univ _, hs⟩⟩
end ReciprocityTheory.ChartRestriction.DS.G2
