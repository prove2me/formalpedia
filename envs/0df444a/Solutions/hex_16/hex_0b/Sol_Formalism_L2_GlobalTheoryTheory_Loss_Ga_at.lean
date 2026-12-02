-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.Ga_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:27:38.490595+00:00
-- url     : https://prove2.me/submissions/d339d44e-a76f-4b57-9751-b18ae327301d

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_97.hex_6b.Thm_Formalism_L2_GlobalTheoryTheory_Loss_sum_places
import Theorems.hex_a9.hex_58.Thm_Formalism_L2_GlobalTheoryTheory_Loss_tauP_eq_zero_of_not_cand
import Theorems.hex_da.hex_8a.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pa_not_cand_above
import Theorems.hex_40.hex_e5.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pa_gainQ_above
import Theorems.hex_0d.hex_34.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pa_mem_PsAt
import Theorems.hex_2e.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pa_lt_bndP
import Theorems.hex_35.hex_87.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pa_entry
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_6b.hex_c8.Thm_Formalism_MainNotions_Lnk_Mod_sum_places
import Theorems.hex_cd.hex_75.Thm_Formalism_MainNotions_Lnk_sz_eq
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
variable {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (Cr C bo : ℝ)
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (H : PtH X K Cr) : (ldAt X K C bo).Ga (SizeData₂.lifts D) = L.Ga := by
  classical
  set h : ℕ → ℝ := fun p => if InertK D p then
        (∑ j ∈ SizeData₂.lifts D, gainQ X K j p) - G.tauP X K (G.aL L) (G.bL L) p else 0 with hh
  have e1 : L.Ga = 2 * ∑ w ∈ L.supp, Lnk.lE w * h (D.what₂.places.resChar w) := by
    unfold SizeData₂.Ga
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [Lnk.sz_eq, pa_entry X K Cr H w hw]
  have habove : ∀ p : ℕ, L.sc.X'' D.R.n < (p : ℝ) →
      (∑ j ∈ SizeData₂.lifts D, gainQ X K j p) - G.tauP X K (G.aL L) (G.bL L) p = 0 := by
    intro p hp
    rw [tauP_eq_zero_of_not_cand X K _ _ p (pa_not_cand_above K p hp), sub_zero]
    exact Finset.sum_eq_zero fun j _ => pa_gainQ_above X K j p hp
  have e2 := sum_places L.supp ((PsAt L).filter (fun p => (p : ℝ) ≤ L.sc.X'' D.R.n)) h
    (fun p hp => (pa_mem_PsAt.1 (Finset.mem_filter.1 hp).1).2.1)
    (fun p hp w hw => H.supp_sat w (by rw [hw]; exact (Finset.mem_filter.1 hp).2))
    (fun w _ hq => by
      by_cases hI : InertK D (D.what₂.places.resChar w)
      · simp only [hh, if_pos hI]
        apply habove
        by_contra hle
        rw [not_lt] at hle
        exact hq (Finset.mem_filter.2 ⟨pa_mem_PsAt.2 ⟨pa_lt_bndP hle, D.what₂.places.resChar_prime w, hI⟩, hle⟩)
      · simp only [hh, if_neg hI])
  rw [e1, e2]
  show GaW (PsAt L) (SizeData₂.lifts D) (fun p => Real.log p) (gainQ X K) (G.tauP X K (G.aL L) (G.bL L)) = _
  unfold GaW
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hI := (pa_mem_PsAt.1 hp).2.2
  by_cases hle : (p : ℝ) ≤ L.sc.X'' D.R.n
  · rw [if_pos hle]
    simp only [hh, if_pos hI]
  · rw [if_neg hle, habove p (not_le.1 hle), mul_zero]
end Formalism.L2.GlobalTheoryTheory.Loss
