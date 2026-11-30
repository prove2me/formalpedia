-- Prove2me | solution 1 for Formalism.MainNotions.DIV.degree_count_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:27:37.14835+00:00
-- url     : https://prove2.me/submissions/e733e92d-4554-4807-95ea-ba210f267e3e

import Mathlib
import Definitions.hex_dc.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutKapD
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_d1.hex_c2.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_PropositionATypePrimesAdmissible
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_a1.hex_3b.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_NormDecompositionCondOfJetConsequence
import Theorems.hex_57.hex_ab.Thm_Formalism_MainNotions_DIV_Dpm_eq_fockDeg
import Theorems.hex_2c.hex_6a.Thm_Formalism_MainNotions_DIV_deg_core
import Theorems.hex_3e.hex_34.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_succ_succ
import Theorems.hex_22.hex_fd.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_succ_zero
import Theorems.hex_4a.hex_bf.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_zero_succ
import Theorems.hex_b2.hex_3c.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_zero_zero
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_fd.hex_cb.Thm_Formalism_MainNotions_DIV_CutDivD_l2
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_28.hex_4f.Thm_Formalism_MainNotions_WeightDegreeSizes_isTopAt_tauOfTop
import Theorems.hex_89.hex_51.Thm_Formalism_MainNotions_WeightDegreeSizes_not_notTop
import Theorems.hex_7b.hex_0b.Thm_Formalism_MainNotions_WeightDegreeSizes_sum_top
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_succ_succ
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_succ_zero
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_zero_succ
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_zero_zero
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.BasicNotions.DV
variable {D : D7}
namespace Formalism.MainNotions.DIV
theorem _root_.solution {nch : NChoice D} (X : LiftErrorLocal.Loc D nch) (L : SizeData₂ D) (EX : ErrX D) (C1 C2 C3 CD : ℝ)
    (hC : LiftErrorLocal.JetConsequence D L EX C1 C2 C3) (hD : LiftErrorLocal.ThetaAdjointPositiveScalar D L CD) (hk : KapDef D)
    (hw : ∀ j τ, 0 ≤ wj D j τ) (hSc : 0 ≤ L.Sc) (hη : 0 ≤ L.etaSz) (hb : 0 ≤ L.sc.b' / L.sc.x) :
    WeightDegreeSizes.DegreeCountBound D L (max C3 0 + 2 * max CD 0) := by
  classical
  intro u j hj
  have hj' : 1 ≤ j ∧ j ≤ D.R.m := Finset.mem_Icc.1 hj
  obtain ⟨ha, hb', -⟩ := hC.2.2.2 u j hj
  have hd := hD hk j hj
  rw [← Dpm_eq_fockDeg X j hj'.1 hj'.2]
  have split : ∀ g : D.what₂.Tau → ℝ, ∑ τ, g τ =
      ∑ τ ∈ Finset.univ.filter (fun τ => WeightDegreeSizes.NotTop D τ), g τ + ∑ t : D.host.TT, g (WeightDegreeSizes.tauOfTop D t) := by
    intro g
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun τ => WeightDegreeSizes.NotTop D τ) g]
    congr 1
    convert WeightDegreeSizes.sum_top D g
  set S1 : ℝ := (D.R.k : ℝ) * L.Sc + (D.R.m : ℝ) * D.R.t * L.etaSz with hS1
  set b1 : ℝ := L.sc.b' / L.sc.x with hb1
  set P : ℝ := max C3 0 with hP
  have hP0 : 0 ≤ P := le_max_right _ _
  have ht1 : (1 : ℝ) ≤ D.R.t := by
    have := D.R.three_m_lt_t
    exact_mod_cast (by omega : 1 ≤ D.R.t)
  have hmη : 0 ≤ (D.R.m : ℝ) * L.etaSz := mul_nonneg (Nat.cast_nonneg _) hη
  have hS0 : 0 ≤ (D.R.k : ℝ) * L.Sc + (D.R.m : ℝ) * L.etaSz := add_nonneg (mul_nonneg (Nat.cast_nonneg _) hSc) hmη
  have hS01 : (D.R.k : ℝ) * L.Sc + (D.R.m : ℝ) * L.etaSz ≤ S1 := by
    have : (D.R.m : ℝ) * L.etaSz ≤ (D.R.m : ℝ) * D.R.t * L.etaSz := by
      nlinarith [mul_nonneg (sub_nonneg.2 ht1) hmη]
    simp only [hS1]; linarith
  have hS1n : 0 ≤ S1 := le_trans hS0 hS01
  have hW : 0 ≤ ∑ τ, wj D j τ := Finset.sum_nonneg fun τ _ => hw j τ

  have hA : |(∑ τ, (nuAbs D u j τ - ((D.R.k : ℝ) - 1) * wj D j τ)) - WeightDegreeSizes.sumA L| ≤
      (∑ τ, wj D j τ) + (D.R.f : ℝ) * (P * S1) + (D.host.TT.card : ℝ) * (P * b1) := by
    have e : (∑ τ, (nuAbs D u j τ - ((D.R.k : ℝ) - 1) * wj D j τ)) - WeightDegreeSizes.sumA L =
        ∑ τ ∈ Finset.univ.filter (fun τ => WeightDegreeSizes.NotTop D τ), ((nuAbs D u j τ - (D.R.k : ℝ) * wj D j τ) + wj D j τ) +
          ∑ t : D.host.TT, (nuAbs D u j (WeightDegreeSizes.tauOfTop D t) -
            ((L.aT t : ℝ) + ((D.R.k : ℝ) - 1) * wj D j (WeightDegreeSizes.tauOfTop D t))) := by
      rw [split, WeightDegreeSizes.sumA, add_sub_assoc, ← Finset.sum_sub_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun τ _ => by ring
      · exact Finset.sum_congr rfl fun t _ => by ring
    have b1' : |∑ τ ∈ Finset.univ.filter (fun τ => WeightDegreeSizes.NotTop D τ),
        ((nuAbs D u j τ - (D.R.k : ℝ) * wj D j τ) + wj D j τ)| ≤
        ∑ τ ∈ Finset.univ.filter (fun τ => WeightDegreeSizes.NotTop D τ), (P * S1 + wj D j τ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ hτ => ?_)
      have hn : WeightDegreeSizes.NotTop D τ := (Finset.mem_filter.1 hτ).2
      have h1 : |nuAbs D u j τ - (D.R.k : ℝ) * wj D j τ| ≤ C3 * S1 :=
        ha τ fun t ht => WeightDegreeSizes.not_notTop (D := D) (τ := τ) (t := t) ht hn
      have h2 : C3 * S1 ≤ P * S1 := mul_le_mul_of_nonneg_right (le_max_left _ _) hS1n
      obtain ⟨l1, l2⟩ := abs_le.1 h1
      have h0 := hw j τ
      rw [abs_le]
      constructor <;> linarith
    have b2' : |∑ t : D.host.TT, (nuAbs D u j (WeightDegreeSizes.tauOfTop D t) -
        ((L.aT t : ℝ) + ((D.R.k : ℝ) - 1) * wj D j (WeightDegreeSizes.tauOfTop D t)))| ≤
        ∑ _t : D.host.TT, (P * S1 + P * b1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
      have h1 : |nuAbs D u j (WeightDegreeSizes.tauOfTop D t) -
          ((L.aT t : ℝ) + ((D.R.k : ℝ) - 1) * wj D j (WeightDegreeSizes.tauOfTop D t))| ≤ C3 * (S1 + b1) :=
        hb' (WeightDegreeSizes.tauOfTop D t) t (WeightDegreeSizes.isTopAt_tauOfTop D t)
      have h2 : C3 * (S1 + b1) ≤ P * (S1 + b1) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hS1n hb)
      linarith
    have c1 : ∑ τ ∈ Finset.univ.filter (fun τ => WeightDegreeSizes.NotTop D τ), (P * S1 + wj D j τ) +
        ∑ _t : D.host.TT, (P * S1 + P * b1) ≤
        (∑ τ, wj D j τ) + (D.R.f : ℝ) * (P * S1) + (D.host.TT.card : ℝ) * (P * b1) := by
      have s1 : ∑ _τ : D.what₂.Tau, P * S1 = ∑ _τ ∈ Finset.univ.filter (fun τ => WeightDegreeSizes.NotTop D τ), P * S1 +
          ∑ _t : D.host.TT, P * S1 := split fun _ => P * S1
      rw [Finset.sum_const, Finset.card_univ, D.what₂.card_Tau, nsmul_eq_mul] at s1
      have s2 : ∑ τ ∈ Finset.univ.filter (fun τ => WeightDegreeSizes.NotTop D τ), wj D j τ ≤ ∑ τ, wj D j τ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun τ _ _ => hw j τ
      have s3 : ∑ _t : D.host.TT, P * b1 = (D.host.TT.card : ℝ) * (P * b1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, s3]
      linarith
    rw [e]
    obtain ⟨l1, l2⟩ := abs_le.1 b1'
    obtain ⟨l3, l4⟩ := abs_le.1 b2'
    rw [abs_le]
    constructor <;> linarith
  have hkN : 0 ≤ (D.R.k : ℝ) * Formalism.MainNotions.G.Nm D := mul_nonneg (Nat.cast_nonneg _) (by unfold Formalism.MainNotions.G.Nm; exact Nat.cast_nonneg _)
  have hkt : 0 ≤ (D.R.k : ℝ) * D.R.t := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have htN : (D.R.k : ℝ) * D.R.t ≤ (D.R.k : ℝ) * Formalism.MainNotions.G.Nm D := by
    have h0 : D.R.t ≤ D.R.N D.R.m := by
      have := D.R.two_le_m
      unfold Formalism.BasicNotions.Ranks.N
      nlinarith
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    unfold Formalism.MainNotions.G.Nm
    exact_mod_cast h0
  have hB : |(LiftErrorLocal.Dpm D j : ℝ) - ∑ τ, ((D.R.k : ℝ) - 1) * wj D j τ| ≤
      max CD 0 * D.R.f * (((D.R.k : ℝ) * L.Sc + (D.R.m : ℝ) * L.etaSz) +
        ((D.R.k : ℝ) * Formalism.MainNotions.G.Nm D + (D.R.k : ℝ) * D.R.t)) := by
    refine hd.trans ?_
    have : CD * (D.R.f : ℝ) ≤ max CD 0 * D.R.f := mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
    have e : (D.R.k : ℝ) * L.Sc + (D.R.m : ℝ) * L.etaSz + (D.R.k : ℝ) * ((D.R.N D.R.m : ℝ) + D.R.t) =
        ((D.R.k : ℝ) * L.Sc + (D.R.m : ℝ) * L.etaSz) + ((D.R.k : ℝ) * Formalism.MainNotions.G.Nm D + (D.R.k : ℝ) * D.R.t) := by
      unfold Formalism.MainNotions.G.Nm; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right this (add_nonneg hS0 (add_nonneg hkN hkt))
  have key := deg_core hA hB hW (Nat.cast_nonneg _) hS0 hS01 hkN htN (Nat.cast_nonneg _) hb hP0 (le_max_right CD 0)
  have e1 : (∑ τ, nuAbs D u j τ) - (LiftErrorLocal.Dpm D j : ℝ) - WeightDegreeSizes.sumA L =
      ((∑ τ, (nuAbs D u j τ - ((D.R.k : ℝ) - 1) * wj D j τ)) - WeightDegreeSizes.sumA L) -
        ((LiftErrorLocal.Dpm D j : ℝ) - ∑ τ, ((D.R.k : ℝ) - 1) * wj D j τ) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [e1]
  refine key.trans (le_of_eq ?_)
  unfold WeightDegreeSizes.errG
  simp only [hS1, hb1]
  ring
end Formalism.MainNotions.DIV
