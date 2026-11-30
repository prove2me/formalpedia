-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.qc_pad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:13:51.88217+00:00
-- url     : https://prove2.me/submissions/8bc1ef81-1512-4bde-99c9-17929b1ce141

import Definitions.hex_02.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DerivativeRepresentation
import Definitions.hex_08.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_InitialMinorLiftFirstEntry
import Theorems.hex_7b.hex_69.Thm_Formalism_MainNotions_flipOneThree_Pf_qc_rowA_one
import Theorems.hex_07.hex_2c.Thm_Formalism_MainNotions_flipOneThree_Pf_qcRes_apply
import Theorems.hex_ae.hex_96.Thm_Formalism_MainNotions_flipOneThree_Pf_qc_res_minor
import Theorems.hex_0f.hex_3b.Thm_Formalism_MainNotions_flipOneThree_Pf_initial_minor_lift_first_entry
import Theorems.hex_56.hex_bc.Thm_Formalism_MainNotions_flipOneThree_Pf_qc_rowL_lift
import Theorems.hex_2a.hex_27.Thm_Formalism_MainNotions_flipOneThree_Pf_qc_lift_mem
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_69.Thm_Formalism_MainNotions_flipOneThree_Pf_qcOm_zero
import Theorems.hex_ce.hex_69.Thm_Formalism_MainNotions_flipOneThree_Pf_qc_empty_minor
import Theorems.hex_db.hex_ac.Thm_Formalism_MainNotions_flipOneThree_Pf_qc_pow_mem
import Theorems.hex_8e.hex_ec.Thm_Formalism_MainNotions_flipOneThree_Pf_rowA_mul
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (A : Type) [CommRing A] (r : ℕ) : ∀ e : ℕ,
    ∃ z ∈ dualWeyl A (r + 1 + 1) (r + 1 + 1) (shapeC e (0 : Fin r → ℕ)), RowA 0 z e ∧ RowA (Fin.last (r + 1)) z 0 ∧
      resY A r z = 1 := by
  intro e
  have hs' : 0 + 1 ≤ r + 1 + 1 := by omega
  have hmem := qc_lift_mem A r 0 (Nat.zero_le r) hs' Fin.elim0
  rw [qcOm_zero] at hmem
  have hres : resY A r (initMinor A (qcLiftI (Fin.elim0 : Fin 0 → Fin r)) hs') = 1 := by
    rw [qc_res_minor A r 0 (Nat.zero_le r) hs' Fin.elim0]
    exact qc_empty_minor A 0 _ _ rfl
  refine ⟨(initMinor A (qcLiftI (Fin.elim0 : Fin 0 → Fin r)) hs') ^ e, ?_, ?_, ?_, ?_⟩
  · have := qc_pow_mem A (r + 1 + 1) (r + 1 + 1) _ _ hmem e
    convert this using 2
    funext t
    simp only [Pi.smul_apply, smul_eq_mul]
    unfold shapeC
    split_ifs
    · simp
    · cases midOf t <;> simp
  · induction e with
    | zero => simpa using qc_rowA_one (K := A) (n := r + 1 + 1) (0 : Fin (r + 1 + 1))
    | succ e ih =>
      rw [pow_succ]
      exact rowA_mul _ _ _ _ _ ih (initial_minor_lift_first_entry A r 0 hs' Fin.elim0)
  · induction e with
    | zero => simpa using qc_rowA_one (K := A) (n := r + 1 + 1) (Fin.last (r + 1))
    | succ e ih =>
      rw [pow_succ]
      exact rowA_mul _ _ _ _ _ ih (qc_rowL_lift A r 0 hs' Fin.elim0)
  · rw [← qcRes_apply, map_pow, qcRes_apply, hres, one_pow]
end Formalism.MainNotions.flipOneThree.Pf
