-- Prove2me | solution 1 for GlobalTheory.SignBasis.signInv_diag_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:35:21.72629+00:00
-- url     : https://prove2.me/submissions/a79644c5-9bc0-4e48-a197-c49194f9d214

import Mathlib
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_f1.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SignInvolutionDiagonalIff
import Theorems.hex_0d.hex_d2.Thm_GlobalTheory_SignBasis_form_eq_sum
import Theorems.hex_06.hex_f4.Thm_GlobalTheory_SignBasis_re_form_eq_sum
import Theorems.hex_8e.hex_cb.Thm_GlobalTheory_SignBasis_re_ne_zero
import Theorems.hex_c5.hex_e3.Thm_GlobalTheory_SignBasis_isCompl_coordSub
import Theorems.hex_c7.hex_56.Thm_GlobalTheory_SignBasis_sum_pos_of_coord
import Theorems.hex_da.hex_be.Thm_GlobalTheory_SignBasis_apply_eq_smul
import Theorems.hex_3b.hex_01.Thm_GlobalTheory_SignBasis_mem_of_fixed
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_98.hex_39.Thm_GlobalTheory_FockCompare_tauE_star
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix GlobalTheory.FockCompare GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
open scoped TensorProduct ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SignBasis
namespace GlobalTheory.SignBasis
theorem _root_.solution : ∀ (D : D7) (V : HSp D) (b : Module.Basis (Fin V.rank) D.host.E V.V), (∀ i j, i ≠ j → V.hT (b i) (b j) = 0) → ∀ (τ : D.what₂.Tau) (s : Module.End D.host.E V.V), (IsSignInv V τ s ∧ ∀ i, s (b i) = b i ∨ s (b i) = -b i) ↔ ∀ i, s (b i) = if 0 < (tauE D τ (V.hT (b i) (b i))).re then b i else -b i := by
  intro D V b hb τ s
  have ht := tauE_star (D := D) τ
  have hne := re_ne_zero V.hT V.herm V.nondeg b hb (tauE D τ) ht
  constructor
  · rintro ⟨⟨P, N, hd, hP, hN⟩, hs⟩ i
    rcases hs i with h | h
    · rw [if_pos (hd.pos _ (mem_of_fixed hd.compl s hP hN _ h) (b.ne_zero i)), h]
    · have : b i ∈ N := mem_of_fixed hd.compl.symm (-s) (fun x hx => by rw [LinearMap.neg_apply, hN x hx, neg_neg])
        (fun x hx => by rw [LinearMap.neg_apply, hP x hx]) _ (by rw [LinearMap.neg_apply, h, neg_neg])
      rw [if_neg (hd.neg _ this (b.ne_zero i)).not_gt, h]
  · intro hs
    refine ⟨⟨coordSub b fun i => 0 < (tauE D τ (V.hT (b i) (b i))).re,
      coordSub b fun i => ¬ 0 < (tauE D τ (V.hT (b i) (b i))).re,
      ⟨isCompl_coordSub b _, fun x hx y hy => ?_, fun x hx h0 => ?_, fun x hx h0 => ?_⟩, fun x hx => ?_, fun x hx => ?_⟩,
      fun i => ?_⟩
    · rw [form_eq_sum V.hT b hb]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : 0 < (tauE D τ (V.hT (b i) (b i))).re
      · rw [hy i (not_not.2 hi), mul_zero, zero_mul]
      · rw [hx i hi, star_zero, zero_mul, zero_mul]
    · rw [re_form_eq_sum V.hT b hb _ ht]
      exact sum_pos_of_coord b _ _ _ (fun i hi => hi) x hx h0
    · rw [re_form_eq_sum V.hT b hb _ ht]
      have := sum_pos_of_coord b (tauE D τ) _ (fun i => -(tauE D τ (V.hT (b i) (b i))).re)
        (fun i hi => neg_pos.2 (lt_of_le_of_ne (not_lt.1 hi) (hne i))) x hx h0
      simp only [mul_neg, Finset.sum_neg_distrib] at this
      exact neg_pos.1 this
    · have := apply_eq_smul b _ s 1 (fun i hi => by rw [hs i, if_pos hi, one_smul]) x hx
      rwa [one_smul] at this
    · have := apply_eq_smul b _ s (-1) (fun i hi => by rw [hs i, if_neg hi, neg_one_smul]) x hx
      rwa [neg_one_smul] at this
    · rw [hs i]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
end GlobalTheory.SignBasis
