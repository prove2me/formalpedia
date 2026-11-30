-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.formalDegreeBound_all_unitaryGroups
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:21:32.108463+00:00
-- url     : https://prove2.me/submissions/61fcf47f-e904-431d-a91b-894b52c7bf01

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_e4.hex_03.Def_Formalism_GL3MeanSquares_GenusMassVolumeResults
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_62.hex_ea.Def_Formalism_GL3MeanSquares_FinalB
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Theorems.hex_95.hex_02.Thm_Formalism_MainNotions_StandardLattice_factorial_product_pos
import Theorems.hex_49.hex_dd.Thm_Formalism_MainNotions_StandardLattice_count_plus_add_count_minus
import Theorems.hex_10.hex_0a.Thm_Formalism_MainNotions_StandardLattice_formalDegree_pos_discreteSeries
import Theorems.hex_e5.hex_0c.Thm_Formalism_MainNotions_StandardLattice_formalDegreeFactor_eq_prod
import Theorems.hex_6a.hex_59.Thm_Formalism_MainNotions_StandardLattice_formalDegreeFactor_pos_of_strictAnti
import Theorems.hex_e1.hex_e4.Thm_Formalism_MainNotions_StandardLattice_grassmannVolumeConst_pos
import Theorems.hex_61.hex_de.Thm_Formalism_MainNotions_StandardLattice_inv_grassmannVolumeConst_eq
import Theorems.hex_c5.hex_d9.Thm_Formalism_MainNotions_StandardLattice_harishChandraAbs_pos_of_strictAnti
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_46.hex_ae.Thm_Formalism_HermitianLattices_GenusMassVolumes_grassmannian_volume
import Theorems.hex_b5.hex_97.Thm_Formalism_HermitianLattices_GenusMassVolumes_joint_lower_bound
import Theorems.hex_b0.hex_46.Thm_Formalism_HermitianLattices_GenusMassVolumes_joint_upper_bound
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_67.hex_60.Thm_Formalism_MainNotions_StandardLattice_dimV_eq_fdegHC
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
open Formalism.MainNotions.S MeasureTheory
open scoped InnerProductSpace
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : D7) (C3 c0 : ℝ) (hc0 : 0 < c0) (hC : 2 / c0 ≤ C3) (hS : NonvanishingBesselPeriod D)
    (hT : FamilyMassLastLine D) (hL : FormalDegreeLowerBound D C3) (hU : FormalDegreeUpperBound D C3 c0) : RepresentationDimensionGeneral D C3 := by
  intro N ε lam ep0 h0 H _ _ σ w p q hlam hgap he1 he2 hh hDS hw
  have hdat : TheoremThreeHypotheses C3 ε lam ep0 h0 := ⟨hlam, hgap, he1, he2, hh⟩
  have : CompleteSpace H := hDS.1
  have hd := formalDegree_pos_discreteSeries D hS N ε lam hlam H σ hDS w hw
  have hτ := (hT N ε lam hlam H σ hDS).2
  have hτp : 0 < (Module.finrank ℂ (lowKSub ε lam σ) : ℝ) := by rw [hτ]; exact formalDegreeFactor_pos_of_strictAnti ε lam hlam.1
  have hpq : nPlus ε + nMinus ε = N := count_plus_add_count_minus N ε
  have hep : 0 < ep0 := lt_of_lt_of_le (Real.exp_pos _) he1
  have hinv := inv_grassmannVolumeConst_eq (nPlus ε) (nMinus ε)
  rw [hpq] at hinv
  constructor
  · obtain ⟨Z, hZ0, hZ1, hZ⟩ := hL N ε lam ep0 h0 H σ w hdat hDS hw
    rw [← dimV_eq_fdegHC lam hlam.1]
    exact Formalism.HermitianLattices.GenusMassVolumes.joint_lower_bound N lam ε _ (Module.finrank ℂ (lowKSub ε lam σ) : ℝ)
      (cGr (nPlus ε) (nMinus ε)) ep0 Z (fun a b hab => hlam.1 hab) hd (grassmannVolumeConst_pos _ _) hep (by linarith) hZ0 hZ1
      hinv (by rw [hτ]; exact formalDegreeFactor_eq_prod ε lam) hZ
  · have hUU := hU N ε lam ep0 h0 H σ w hdat hDS hw
    have hexp : p * q = ((nPlus ε * nMinus ε : ℕ) : ℝ) := by push_cast; rfl
    rw [hexp, Real.rpow_natCast]
    by_cases h0pq : nPlus ε * nMinus ε = 0
    · have hc1 : cGr (nPlus ε) (nMinus ε) = 1 := by
        have hp := factorial_product_pos N
        rcases Nat.mul_eq_zero.1 h0pq with h | h
        · have hq : nMinus ε = N := by omega
          unfold cGr; rw [h, hq]; simp [facProd]; exact hp.ne'
        · have hq : nPlus ε = N := by omega
          unfold cGr; rw [h, hq]; simp [facProd]; exact hp.ne'
      rw [h0pq, hc1] at hUU
      rw [h0pq]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, one_mul] at hUU ⊢
      rw [le_div_iff₀ hd] at hUU
      nlinarith
    · have hp1 : 1 ≤ nPlus ε := Nat.pos_of_ne_zero fun h => h0pq (by rw [h, Nat.zero_mul])
      have hq1 : 1 ≤ nMinus ε := Nat.pos_of_ne_zero fun h => h0pq (by rw [h, Nat.mul_zero])
      have hlp := harishChandraAbs_pos_of_strictAnti lam hlam.1 (by omega)
      have hg : 1 / cGr (nPlus ε) (nMinus ε) ≤ Real.pi ^ (nPlus ε * nMinus ε) := by
        rw [inv_grassmannVolumeConst_eq]
        exact (Formalism.HermitianLattices.GenusMassVolumes.grassmannian_volume (nPlus ε) (nMinus ε)).2
      have key := Formalism.HermitianLattices.GenusMassVolumes.joint_upper_bound (nPlus ε) (nMinus ε) N _
        (Module.finrank ℂ (lowKSub ε lam σ) : ℝ) (cGr (nPlus ε) (nMinus ε)) c0 (lamAbs lam) hd hτp
        (grassmannVolumeConst_pos _ _) hc0 hlp (by omega) hg hUU
      refine le_trans key ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine pow_le_pow_left₀ (by positivity) ?_ _
      have e : C3 * p * q * (N : ℝ) * lamAbs lam = C3 * (((nPlus ε * nMinus ε : ℕ) : ℝ) * N * lamAbs lam) := by
        rw [← hexp]; ring
      rw [e, mul_assoc, mul_assoc]
      rw [← mul_assoc ((nPlus ε * nMinus ε : ℕ) : ℝ)]
      exact mul_le_mul_of_nonneg_right hC (by positivity)
end Formalism.MainNotions.StandardLattice
