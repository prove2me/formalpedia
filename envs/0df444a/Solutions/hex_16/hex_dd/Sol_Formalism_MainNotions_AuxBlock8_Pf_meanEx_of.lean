-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.meanEx_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:59:19.231209+00:00
-- url     : https://prove2.me/submissions/1cdb238e-33b9-4101-8616-1eefef16816b

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Mathlib.NumberTheory.Harmonic.Bounds
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
import Theorems.hex_72.hex_14.Thm_Formalism_MainNotions_AuxBlock8_Pf_Sig_nonneg
import Theorems.hex_c3.hex_8a.Thm_Formalism_MainNotions_AuxBlock8_Pf_box_nonempty
import Theorems.hex_eb.hex_1a.Thm_Formalism_MainNotions_AuxBlock8_Pf_winA_nonempty
import Theorems.hex_26.hex_94.Thm_Formalism_MainNotions_AuxBlock8_Pf_winB_nonempty
import Theorems.hex_0d.hex_2f.Thm_Formalism_MainNotions_AuxBlock8_Pf_sum_Sig_le
import Theorems.hex_42.hex_a0.Thm_Formalism_MainNotions_AuxBlock8_Pf_mem_candF
import Theorems.hex_f2.hex_52.Thm_Formalism_MainNotions_AuxBlock8_Pf_sum_cand_le
import Theorems.hex_68.hex_29.Thm_Formalism_MainNotions_AuxBlock8_Pf_ZZ_le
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
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (X : Inst D L) (K : Consts) (hK : K.Nonneg) (Cm : ℝ) (h8 : adm8 D L X K Cm)
    (N : NumMean D L K Cm) (hI : RestHypI X K) (hρ : rho D K L.sc ≤ rhoB D K L.sc) (h2 : Conclusion2 D L X K) : MeanEx X K := by
  have hS : ∀ a b p, Cand D L K p → 0 ≤ Sig X K a b p :=
    fun a b p hc => Sig_nonneg X K hK Cm h8 N hI hρ a b p hc
  unfold MeanEx
  refine ⟨hS, ?_⟩
  have hx : 0 < L.sc.x := lt_trans zero_lt_one L.sc.one_lt_alt
  have key : ∑ a ∈ box D (winA D L.sc), ∑ b ∈ box D (winB D K L.sc), ZZ X K a b ≤
      ((box D (winA D L.sc)).card : ℝ) * ((box D (winB D K L.sc)).card : ℝ) * (L.sc.x ^ (-9 : ℝ) / 4) := by
    calc _ ≤ ∑ a ∈ box D (winA D L.sc), ∑ b ∈ box D (winB D K L.sc), ∑ p ∈ candF D L K,
            Real.log p / p * (L.sc.x ^ L.sc.eps + 1) * Sig X K a b p :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ZZ_le X K a b (hS a b)
      _ = ∑ p ∈ candF D L K, Real.log p / p * (L.sc.x ^ L.sc.eps + 1) *
            ∑ a ∈ box D (winA D L.sc), ∑ b ∈ box D (winB D K L.sc), Sig X K a b p := by
          simp only [Finset.mul_sum]
          exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
      _ ≤ ∑ p ∈ candF D L K, Real.log p / p * (L.sc.x ^ L.sc.eps + 1) *
            (((box D (winA D L.sc)).card : ℝ) * ((box D (winB D K L.sc)).card : ℝ) *
              ((D.R.m : ℝ) * (D.host.TT.card : ℝ) * L.sc.x ^ (-12 : ℝ))) := by
          refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
            (sum_Sig_le X K Cm N h2 p (mem_candF.mp hp).2) ?_
          have := Real.log_natCast_nonneg p
          positivity
      _ = ((box D (winA D L.sc)).card : ℝ) * ((box D (winB D K L.sc)).card : ℝ) *
            ((L.sc.x ^ L.sc.eps + 1) * (D.R.m : ℝ) * (D.host.TT.card : ℝ) * L.sc.x ^ (-12 : ℝ)) *
            ∑ p ∈ candF D L K, Real.log p / p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          ring
      _ ≤ ((box D (winA D L.sc)).card : ℝ) * ((box D (winB D K L.sc)).card : ℝ) *
            ((L.sc.x ^ L.sc.eps + 1) * (D.R.m : ℝ) * (D.host.TT.card : ℝ) * L.sc.x ^ (-12 : ℝ)) *
            (L.sc.x ^ (L.sc.eps / 3) * (2 + L.sc.x ^ (L.sc.eps / 3))) := by
          refine mul_le_mul_of_nonneg_left (sum_cand_le K) ?_
          positivity
      _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left N.tot (by positivity)
  have hA := box_nonempty (D := D) _ (winA_nonempty K Cm N)
  have hB := box_nonempty (D := D) _ (winB_nonempty K Cm N)
  have key2 : ∑ a ∈ box D (winA D L.sc), ∑ b ∈ box D (winB D K L.sc), ZZ X K a b ≤
      ∑ a ∈ box D (winA D L.sc), ∑ b ∈ box D (winB D K L.sc), L.sc.x ^ (-9 : ℝ) / 4 := by
    refine key.trans (le_of_eq ?_)
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  obtain ⟨a, ha, hab⟩ := Finset.exists_le_of_sum_le hA key2
  obtain ⟨b, hb, hle⟩ := Finset.exists_le_of_sum_le hB hab
  exact ⟨a, ha, b, hb, hle⟩
end Formalism.MainNotions.AuxBlock8.Pf
