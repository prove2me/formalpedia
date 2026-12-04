-- Prove2me | solution 1 for GlobalTheory.TiltFaithful.fixed_of_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:19:43.600186+00:00
-- url     : https://prove2.me/submissions/e70dba37-c497-4308-b36b-b7d359d5d23e

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_4b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormRootSubOneLt
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_b9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTowerTraceAlmostSurjective
import Definitions.hex_da.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicKernelTiltInvariantsFaithful
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1e.hex_3f.Thm_GlobalTheory_Cyc_TraceTilt_sum_shift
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
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc GlobalTheory.Cyc.TraceTilt
open GlobalTheory GlobalTheory.TiltFaithful
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.TiltFaithful
theorem _root_.solution (hn : ∀ (g : GQ l) (x : Om l), ‖g x‖ = ‖x‖) (D A : Subgroup (GQ l))
    (hAD : A ≤ D) (S : Finset (GQ l)) (hS : Reps D A S) (a u : Om l) (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1)
    (haD : ∀ d ∈ D, d a = a) (hu1 : ‖u‖ ≤ 1) (hu : ‖a‖ ≤ ‖∑ s ∈ S, s u‖)
    (hnear : ∀ y : Om l, ‖y‖ ≤ 1 → (∀ n ∈ A, n y = y) → ∀ d ∈ D,
      ‖d (u * y) - u * y‖ ≤ ‖a‖ ^ 3)
    (y : Om l) (hy : ∀ n ∈ A, n y = y) (g : GQ l) (hg : g ∈ D) : g y = y := by
  have hapos : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hdu : ∀ d ∈ D, ‖d u - u‖ ≤ ‖a‖ ^ 3 := fun d hd => by
    simpa using hnear 1 (by simp) (by simp) d hd
  set m : Om l := (S.card : Om l) with hm
  have hsplit : ∀ w : Om l, ∑ s ∈ S, s w = m * w + ∑ s ∈ S, (s w - w) := fun w => by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  have h3 : ‖a‖ ^ 3 < ‖a‖ := pow_lt_self_of_lt_one₀ hapos ha1 (by norm_num)
  have hmu : ‖a‖ ≤ ‖m‖ * ‖u‖ := by
    rw [hsplit] at hu
    have h1 := hu.trans (IsUltrametricDist.norm_add_le_max _ _)
    have h2 : ‖∑ s ∈ S, (s u - u)‖ ≤ ‖a‖ ^ 3 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
        fun s hs => hdu s (hS.1 s hs)
    rcases le_max_iff.1 h1 with h | h
    · rwa [norm_mul] at h
    · linarith
  have hm1 : ‖m‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ _
  have ham : ‖a‖ ≤ ‖m‖ := hmu.trans (mul_le_of_le_one_right (norm_nonneg _) hu1)
  have hau : ‖a‖ ≤ ‖u‖ := hmu.trans (mul_le_of_le_one_left (norm_nonneg _) hm1)
  have hmove : ∀ w : Om l, ‖w‖ ≤ 1 → (∀ n ∈ A, n w = w) → ∀ d ∈ D, ‖d w - w‖ ≤ ‖a‖ ^ 2 := by
    intro w hw1 hw d hd
    have e : u * (d w - w) = (d (u * w) - u * w) + -((d u - u) * d w) := by
      rw [map_mul]; ring
    have h1 : ‖u * (d w - w)‖ ≤ ‖a‖ ^ 3 := by
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hnear w hw1 hw d hd) ?_)
      rw [norm_neg, norm_mul, hn]
      exact (mul_le_of_le_one_right (norm_nonneg _) hw1).trans (hdu d hd)
    rw [norm_mul] at h1
    have h2 := (mul_le_mul_of_nonneg_right hau (norm_nonneg (d w - w))).trans h1
    rw [pow_succ'] at h2
    exact le_of_mul_le_mul_left h2 hapos
  have hsmall : ∀ w : Om l, ‖w‖ ≤ 1 → (∀ n ∈ A, n w = w) → ∑ s ∈ S, s w = 0 → ‖w‖ ≤ ‖a‖ := by
    intro w hw1 hw h0
    rw [hsplit, add_eq_zero_iff_eq_neg] at h0
    have h1 : ‖m * w‖ ≤ ‖a‖ ^ 2 := by
      rw [h0, norm_neg]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
        fun s hs => hmove w hw1 hw s (hS.1 s hs)
    rw [norm_mul] at h1
    have h2 := (mul_le_mul_of_nonneg_right ham (norm_nonneg w)).trans h1
    rw [pow_two] at h2
    exact le_of_mul_le_mul_left h2 hapos
  have hzero : ∀ w : Om l, (∀ n ∈ A, n w = w) → ∑ s ∈ S, s w = 0 → w = 0 := by
    intro w hw h0
    by_contra hw0
    obtain ⟨k, hk1, hk2⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 hw0) ((one_lt_inv₀ hapos).2 ha1)
    have hpos : 0 < ‖a‖ ^ (k + 1) := zpow_pos hapos _
    have h1 := hsmall (a ^ (k + 1) * w) (by
      rw [norm_mul, norm_zpow]
      refine (mul_le_mul_of_nonneg_left hk2 hpos.le).trans ?_
      rw [inv_zpow, mul_inv_cancel₀ hpos.ne'])
      (fun n hnA => by rw [map_mul, map_zpow₀, haD n (hAD hnA), hw n hnA]) (by
        rw [← mul_zero (a ^ (k + 1)), ← h0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [map_mul, map_zpow₀, haD s (hS.1 s hs)])
    rw [norm_mul, norm_zpow] at h1
    have h2 := mul_lt_mul_of_pos_left hk1 hpos
    rw [inv_zpow, zpow_add_one₀ hapos.ne', mul_comm _ ‖a‖, mul_assoc,
      mul_inv_cancel₀ (zpow_pos hapos k).ne', mul_one, mul_comm ‖a‖, ← zpow_add_one₀ hapos.ne'] at h2
    linarith
  have htr : ∀ d ∈ D, d (∑ s ∈ S, s y) = ∑ s ∈ S, s y := fun d hd => by
    rw [map_sum]
    refine sum_shift D A S hS.1 hS.2 (fun g => g y) ?_ d hd
    intro g v _ hv
    change g (v y) = g y
    rw [hy v hv]
  have h0 := hzero (m * y - ∑ s ∈ S, s y)
    (fun n hnA => by rw [map_sub, map_mul, hm, map_natCast, hy n hnA, htr n (hAD hnA)]) (by
      rw [Finset.sum_congr rfl fun s hs => show s (m * y - ∑ s ∈ S, s y) =
        m * s y - ∑ s ∈ S, s y by rw [map_sub, map_mul, hm, map_natCast, htr s (hS.1 s hs)],
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, sub_self])
  have h1 := htr g hg
  rw [← sub_eq_zero.1 h0, map_mul, hm, map_natCast] at h1
  exact mul_left_cancel₀ (norm_pos_iff.1 (hapos.trans_le ham)) h1
end GlobalTheory.TiltFaithful
