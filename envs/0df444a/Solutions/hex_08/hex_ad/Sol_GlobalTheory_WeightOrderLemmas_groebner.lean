-- Prove2me | solution 1 for GlobalTheory.WeightOrderLemmas.groebner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:23:35.495792+00:00
-- url     : https://prove2.me/submissions/c632bd99-9157-4cd6-8ff2-70e086b743b2

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_62.hex_ab.Thm_GlobalTheory_WeightOrderLemmas_le_of_le_add_disj
import Theorems.hex_92.hex_d1.Thm_GlobalTheory_WeightOrderLemmas_div_ideal
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WeightOrderLemmas
open MvPolynomial
open scoped MonomialOrder
variable {σ : Type}
variable {K : Type} [Field K] (m : MonomialOrder.{0,0} σ)
namespace GlobalTheory.WeightOrderLemmas
theorem _root_.solution {ι : Type} (f : ι → MvPolynomial σ K) (hf : ∀ i, f i ≠ 0)
    (hd : ∀ i j, i ≠ j → ∀ v, m.degree (f i) v = 0 ∨ m.degree (f j) v = 0) (S : Finset ι) :
    ∀ h ∈ Ideal.span (f '' S), h ≠ 0 → ∃ i ∈ S, m.degree (f i) ≤ m.degree h := by
  classical
  induction S using Finset.induction_on with
  | empty => intro h hh h0; simp at hh; exact absurd hh h0
  | insert k S hk ih =>
    intro h hh h0
    rw [Finset.coe_insert, Set.image_insert_eq, Ideal.mem_span_insert] at hh
    obtain ⟨g, z, hz, rfl⟩ := hh
    obtain ⟨s, hs1, hs2⟩ := div_ideal m f hf S g
    have e : g * f k + z = s * f k + ((g - s) * f k + z) := by ring
    have hz' : (g - s) * f k + z ∈ Ideal.span (f '' S) := add_mem (Ideal.mul_mem_right _ _ hs1) hz
    rw [e] at h0 ⊢
    generalize (g - s) * f k + z = y at *
    by_cases hs : s = 0
    · subst hs
      simp only [zero_mul, zero_add] at h0 ⊢
      obtain ⟨i, hi, hi'⟩ := ih y hz' h0
      exact ⟨i, Finset.mem_insert_of_mem hi, hi'⟩
    have hdeg : m.degree (s * f k) = m.degree s + m.degree (f k) := m.degree_mul hs (hf k)
    by_cases hy : y = 0
    · subst hy
      exact ⟨k, Finset.mem_insert_self _ _, by rw [add_zero, hdeg]; exact le_add_self⟩
    obtain ⟨i, hi, hi'⟩ := ih y hz' hy
    rcases lt_trichotomy (m.toSyn (m.degree y)) (m.toSyn (m.degree (s * f k))) with h1 | h1 | h1
    · exact ⟨k, Finset.mem_insert_self _ _, by rw [m.degree_add_of_lt h1, hdeg]; exact le_add_self⟩
    · exfalso
      rw [m.toSyn.injective h1, hdeg] at hi'
      exact hs2 hs i hi (le_of_le_add_disj hi' (hd i k (by rintro rfl; exact hk hi)))
    · exact ⟨i, Finset.mem_insert_of_mem hi, by rw [add_comm, m.degree_add_of_lt h1]; exact hi'⟩
end GlobalTheory.WeightOrderLemmas
