-- Prove2me | solution 1 for GlobalTheory.CycRing.ga_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:39:08.719804+00:00
-- url     : https://prove2.me/submissions/a198a960-07ae-4c3f-8b61-d1711e6c931b

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Definitions.hex_38.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsPrimitiveRootSubIsUnitOfDvdSubOne
import Definitions.hex_f4.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomic
import Theorems.hex_53.hex_e1.Thm_GlobalTheory_CycRing_const_hom
import Theorems.hex_91.hex_f1.Thm_GlobalTheory_CycRing_dvd_hom_sub
import Theorems.hex_c1.hex_fa.Thm_GlobalTheory_CycRing_sb_X
import Theorems.hex_5e.hex_c1.Thm_GlobalTheory_CycRing_hom_trace
import Theorems.hex_c1.hex_a7.Thm_GlobalTheory_CycRing_inv_trace
import Theorems.hex_ad.hex_c1.Thm_GlobalTheory_CycRing_Inv_of_mul
import Theorems.hex_bd.hex_9a.Thm_GlobalTheory_CycRing_emb_X
import Theorems.hex_2a.hex_d5.Thm_GlobalTheory_CycRing_X_dvd_emb
import Theorems.hex_d5.hex_c6.Thm_GlobalTheory_CycRing_inv_iff
import Theorems.hex_0c.hex_7e.Thm_GlobalTheory_CycRing_ga_X
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open GlobalTheory GlobalTheory.CycRing
open scoped LaurentSeries PowerSeries
open PowerSeries GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare GlobalTheory.PsiShiftProof
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]
namespace GlobalTheory.CycRing
theorem _root_.solution : ∃ κ : k⟦X⟧, constantCoeff κ = 1 ∧
    ga k l (trace k l 1) = emb k l (X * (1 - κ * X)) := by
  obtain ⟨c, hc⟩ := trace_one (k := k) (l := l)
  have h5 : (X : k⟦X⟧) ^ l = X ^ (l - 1) * X := by rw [← pow_succ, Nat.sub_add_cancel hl.out.pos]
  set e : k⟦X⟧ := 1 + X ^ (l - 1) * (1 + X) with he
  have hX : ga k l X = X * e := by
    rw [ga, sb_X, pow_add, pow_one, add_pow_char, one_pow, h5, he]; ring
  obtain ⟨s, hs⟩ := dvd_hom_sub (ga k l) l ⟨1 + X, by rw [hX, he, h5]; ring⟩ (1 + X * c)
  obtain ⟨u, hu⟩ : IsUnit (1 + X * c) := by rw [isUnit_iff_constantCoeff]; simp
  have hS := geom_sum_mul e (l - 1)
  set S := ∑ i ∈ Finset.range (l - 1), e ^ i with hSd
  have hS0 : constantCoeff S = -1 := by
    simp [hSd, he, pred_pos.ne', Nat.cast_pred hl.out.pos]
  have hui : (1 + X * c) * ((u⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) = 1 := by rw [← hu]; simp
  generalize ((u⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) = ui at hui
  have hui0 : constantCoeff ui = 1 := by simpa using congrArg constantCoeff hui
  set κ' := -(S * (1 + X) * (1 + X * c + X ^ (l - 1) * X * s) + X * s) * ui ^ 2 with hκ'
  have key : ga k l (trace k l 1) = trace k l 1 * (1 - trace k l 1 * κ') := by
    rw [h5, sub_eq_iff_eq_add'] at hs
    rw [hc, map_mul, map_pow, hX, mul_pow, hs, hκ']
    have hS' : e ^ (l - 1) = 1 + S * (X ^ (l - 1) * (1 + X)) := by rw [he] at hS ⊢; linear_combination -hS
    rw [hS']
    linear_combination (-(X ^ (l - 1)) ^ 2 * (S * (1 + X) * (1 + X * c + X ^ (l - 1) * X * s) + X * s) *
      ((1 + X * c) * ui + 1)) * hui
  have hinv : Inv l κ' := by
    have h1 : Inv l (trace k l 1 * (1 - trace k l 1 * κ')) := by
      rw [← key, hom_trace _ _ ga_X]; exact inv_trace _
    refine Inv.of_mul fun z hz => ?_
    have := h1.of_mul z hz
    rw [map_sub, map_one] at this
    exact sub_right_injective this
  obtain ⟨κ, hκ⟩ := (inv_iff κ').1 hinv
  refine ⟨κ, ?_, ?_⟩
  · rw [← const_hom _ X_dvd_emb, hκ, hκ']
    simp [hS0, hui0]
  · rw [key, map_mul, map_sub, map_mul, map_one, hκ, emb_X, mul_comm κ']
end GlobalTheory.CycRing
