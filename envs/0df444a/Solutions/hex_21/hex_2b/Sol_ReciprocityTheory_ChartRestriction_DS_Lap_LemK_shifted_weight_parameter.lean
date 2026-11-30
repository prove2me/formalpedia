-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.shifted_weight_parameter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:45:27.095996+00:00
-- url     : https://prove2.me/submissions/9628b0ad-bfd7-4c93-a5f4-58f975cb1a2a

import Definitions.hex_eb.hex_35.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEqAevalProd
import Definitions.hex_a9.hex_c2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_K1V
import Definitions.hex_90.hex_6f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_K2V
import Definitions.hex_b9.hex_ee.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_SingleSmulFin
import Definitions.hex_ff.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_CasimirTensVd
import Definitions.hex_01.hex_b4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ConeNorm
import Definitions.hex_19.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_SchmidCas
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_6e.hex_4b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ThreeAddLeGapBound
import Theorems.hex_29.hex_88.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_strictAnti_of_adjacent
import Theorems.hex_ca.hex_f9.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_sub_le_abs_add
import Theorems.hex_07.hex_a2.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_single_entry_int
import Theorems.hex_9f.hex_75.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_three_add_le_gapBound
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_02.hex_fa.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_aux_statement_19
import Theorems.hex_83.hex_4a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_highestWeightVector_lift
import Theorems.hex_24.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_lowestKType_add_single
import Theorems.hex_b8.hex_ec.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_partialSum_single_bounds
import Theorems.hex_f3.hex_7e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_partialSum_sub
import Theorems.hex_5a.hex_aa.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_rho_adjacent_same_sign
import Theorems.hex_fd.hex_6c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_rootCone_entry_int
import Theorems.hex_ad.hex_50.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_rootCone_unitWeightSum_nat
import Theorems.hex_b8.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_prFst_apply
import Theorems.hex_93.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_prSnd_apply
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
open Finset Polynomial
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution {ε : Fin n → Bool} {lam : Fin n → ℝ} {h : ℝ} {s c0 : Fin n} {ν : Fin n → ℝ}
    (hint : ∀ a, ∃ m : ℤ, lam a - ((n : ℝ) - 1) / 2 = (m : ℝ)) (hGL : GapLap ε lam h)
    (hcone : InRootCone (ν - lowK ε (lam + Pi.single s 1)))
    (hbd : ∀ k, kirrPs k ν ≤ kirrPs k (lowK ε lam + Pi.single c0 1))
    (hdom : ∀ a b : Fin n, a < b → ε a = ε b → ν b ≤ ν a) :
    (∀ a, ∃ m : ℤ, (ν + rhoC ε - rhoN ε) a - ((n : ℝ) - 1) / 2 = (m : ℝ)) ∧
      StrictAnti (ν + rhoC ε - rhoN ε) ∧ GapAtLeast ε (ν + rhoC ε - rhoN ε) (h - 2) ∧
      hNeed ε < h - 2 + 2 ∧ (n : ℝ) * (pOf ε : ℝ) * (qOf ε : ℝ) + 1 < h - 2 ∧
      ν + rhoC ε - rhoN ε = (lam + Pi.single s 1) + (ν - lowK ε (lam + Pi.single s 1)) := by
  obtain ⟨hmono, hh, hN⟩ := hGL
  set γ := ν - lowK ε lam with hγ
  have hγβ : γ = Pi.single s 1 + (ν - lowK ε (lam + Pi.single s 1)) := by
    rw [hγ, lowestKType_add_single]; abel
  have heq' : ν + rhoC ε - rhoN ε = lam + γ := by rw [hγ]; unfold lowK; abel
  have heq : ν + rhoC ε - rhoN ε = (lam + Pi.single s 1) + (ν - lowK ε (lam + Pi.single s 1)) := by
    rw [heq', hγβ]; abel
  have hb0 : ∀ k, 0 ≤ kirrPs k γ := by
    intro k; rw [hγβ, rootCone_entry_int]
    linarith [(highestWeightVector_lift k s).1, partialSum_single_bounds hcone k]
  have hb1 : ∀ k, kirrPs k γ ≤ 1 := by
    intro k; rw [hγ, partialSum_sub]
    have := hbd k; rw [rootCone_entry_int] at this
    linarith [(highestWeightVector_lift k c0).2]
  have hent := aux_statement_19 hb0 hb1
  have hN1 := three_add_le_gapBound ε
  have hg0 : 0 ≤ (n : ℝ) * (pOf ε : ℝ) * (qOf ε : ℝ) := by positivity
  refine ⟨fun a => ?_, ?_, ?_, by linarith, by linarith, heq⟩
  · obtain ⟨m, hm⟩ := hint a
    obtain ⟨z1, hz1⟩ := single_entry_int s a
    obtain ⟨z2, hz2⟩ := rootCone_unitWeightSum_nat hcone a
    refine ⟨m + z1 + z2, ?_⟩
    rw [heq', hγβ]
    simp only [Pi.add_apply]
    rw [hz1, hz2]
    push_cast
    linarith
  · refine strictAnti_of_adjacent fun a b hab => ?_
    have hlt : a < b := Fin.lt_def.2 (by omega)
    by_cases hε : ε a = ε b
    · obtain ⟨h1, h2⟩ := rho_adjacent_same_sign hab hε
      have := hdom a b hlt hε
      simp only [Pi.add_apply, Pi.sub_apply]
      linarith
    · have hl := hmono hlt
      have hg := hh a b hε
      rw [abs_of_pos (by linarith)] at hg
      rw [heq']
      simp only [Pi.add_apply]
      linarith [(hent a).1, (hent b).2]
  · intro a b hε
    rw [heq']
    simp only [Pi.add_apply]
    have := sub_le_abs_add (hh a b hε) (y := γ a - γ b) (c := 2)
      (by linarith [(hent a).1, (hent b).2]) (by linarith [(hent a).2, (hent b).1])
    convert this using 2
    ring
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
