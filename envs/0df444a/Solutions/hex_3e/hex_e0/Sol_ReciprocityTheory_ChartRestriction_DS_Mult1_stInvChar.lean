-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.stInvChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:01:28.536379+00:00
-- url     : https://prove2.me/submissions/8e7b61c8-c898-487b-98cf-d47a5eeed7f9

import Definitions.hex_b1.hex_cc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCharB
import Definitions.hex_d7.hex_0c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvChar
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0f.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvChr_Hpk_sq
import Theorems.hex_ba.hex_c2.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvChr_cStd_conj_re
import Theorems.hex_0e.hex_fa.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvChr_ell_gbar
import Theorems.hex_b6.hex_e8.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvChr_ell_inv_N
import Theorems.hex_7f.hex_25.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvChr_frame_conjugation_fixes_vector
import Theorems.hex_b2.hex_c7.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvChr_gbar_inv
import Theorems.hex_a2.hex_73.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvChr_unit_embWb
import Theorems.hex_6d.hex_03.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvChr_unit_of_frame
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
theorem _root_.solution : StInvChar := by
  intro k r Wp _ _ _ D X _ _ γ hγ m hm
  have hE : IsUnit (embWb k r γ).det := InvChr.unit_embWb (InvChr.unit_of_frame hγ.1)
  have hcc : InvChr.cc γ D.z = D.z := InvChr.frame_conjugation_fixes_vector hE D.z D.T_pos hγ.2
  have hbar : ∀ n : Mat k r, ell k r D.z (gbar k r γ n) = starRingEnd ℂ (ell k r D.z n) :=
    fun n => InvChr.ell_gbar hE D.z hcc n
  have hdet : IsUnit m.det := by
    have hU : m.conjTranspose * Hpk k r * m = Hpk k r := hm.1
    refine Matrix.isUnit_det_of_left_inverse (B := Hpk k r * m.conjTranspose * Hpk k r) ?_
    calc Hpk k r * m.conjTranspose * Hpk k r * m = Hpk k r * (m.conjTranspose * Hpk k r * m) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU, InvChr.Hpk_sq k r]
  have hinv : ell k r D.z m⁻¹ = -ell k r D.z m :=
    InvChr.ell_inv_N D.z D.z_mem m m⁻¹ hm (Matrix.nonsing_inv_mul m hdet)
  have hth : th k r γ m = gbar k r γ m⁻¹ := (InvChr.gbar_inv hE m hdet).symm
  refine ⟨?_, ?_⟩
  · simp only [lam, hbar, InvChr.cStd_conj_re]
  · simp only [psiD, psi, hth, hbar, hinv, map_neg, mul_neg, Complex.neg_re,
      InvChr.cStd_conj_re, neg_neg]
end ReciprocityTheory.ChartRestriction.DS.Mult1
