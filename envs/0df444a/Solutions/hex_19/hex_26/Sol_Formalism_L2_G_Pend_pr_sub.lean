-- Prove2me | solution 1 for Formalism.L2.G.Pend.pr_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:11:49.779221+00:00
-- url     : https://prove2.me/submissions/ed0d8284-803b-4b18-a110-b6d085540873

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Theorems.hex_4e.hex_6b.Thm_Formalism_L2_G_Pend_ap_sub
import Theorems.hex_d3.hex_1a.Thm_Formalism_L2_G_Pend_ap_monomial
import Theorems.hex_39.hex_d5.Thm_Formalism_L2_G_Pend_hasSubst_linS
import Theorems.hex_5f.hex_7a.Thm_Formalism_L2_G_Pend_coeff_prod_linS
import Theorems.hex_b1.hex_30.Thm_Formalism_L2_G_Pend_algebraMap_facS
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_4a.hex_e7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TmLin_apply
import Theorems.hex_64.hex_3b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TminusLin_apply
import Theorems.hex_8f.hex_d5.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLinF_apply
import Theorems.hex_4f.hex_7c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLin_apply
import Theorems.hex_ab.hex_c8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtuLin_apply
import Theorems.hex_ae.hex_1c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ZopLin_apply
import Theorems.hex_27.hex_da.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ecalLin_apply
import Theorems.hex_df.hex_d7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_yvLin_apply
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
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TmLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TminusLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLinF_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtuLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ZopLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ecalLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.yvLin_apply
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
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open MvPolynomial
variable {σ : Type} [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S] {K : Type} [Field K] [Algebra K S]
variable (Lk : σ → σ → K)
namespace Formalism.L2.G.Pend
theorem _root_.solution (Gd : (σ →₀ ℕ) → Prop) [DecidablePred Gd]
    (hGd : ∀ m n, coeff n (aeval (linP fun x y => algebraMap K S (Lk x y)) (monomial m (1 : S))) ≠ 0 → (Gd n ↔ Gd m))
    (Q : MvPolynomial σ S) (f : MvPowerSeries σ K) :
    pr Gd Q (MvPowerSeries.subst (linS Lk) f) = pr Gd (aeval (linT fun x y => algebraMap K S (Lk x y)) Q) f := by
  set L : σ → σ → S := fun x y => algebraMap K S (Lk x y) with hL
  have ha := hasSubst_linS Lk
  let T : Finset (σ →₀ ℕ) :=
    (Q.support.biUnion fun n => (show (Function.support fun d => MvPowerSeries.coeff d f •
      MvPowerSeries.coeff n (d.prod fun s e => linS Lk s ^ e)).Finite from
        MvPowerSeries.coeff_subst_finite ha f n).toFinset) ∪ (aeval (linT L) Q).support
  have hc : ∀ n ∈ Q.support, MvPowerSeries.coeff n (MvPowerSeries.subst (linS Lk) f) =
      ∑ m ∈ T, MvPowerSeries.coeff m f * MvPowerSeries.coeff n (m.prod fun s e => linS Lk s ^ e) := by
    intro n hn
    rw [MvPowerSeries.coeff_subst ha]
    refine finsum_eq_sum_of_support_subset _ ?_
    intro m hm
    refine Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨n, hn, ?_⟩))
    exact (Set.Finite.mem_toFinset _).2 hm

  have hm : ∀ m, ∑ n ∈ Q.support, (if Gd n then facS S n * coeff n (aeval (linP L) (monomial m (1 : S))) else 0) * coeff n Q =
      (if Gd m then facS S m else 0) * coeff m (aeval (linT L) Q) := by
    intro m
    have h0 := ap_sub L Q (monomial m 1)
    rw [ap_monomial] at h0
    by_cases hg : Gd m
    · rw [if_pos hg, ← h0]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hz : coeff n (aeval (linP L) (monomial m (1 : S))) = 0
      · rw [hz]; simp
      · rw [if_pos ((hGd m n hz).2 hg)]
    · rw [if_neg hg, zero_mul]
      refine Finset.sum_eq_zero fun n _ => ?_
      by_cases hz : coeff n (aeval (linP L) (monomial m (1 : S))) = 0
      · rw [hz]; simp
      · rw [if_neg (fun h => hg ((hGd m n hz).1 h)), zero_mul]
  have h2 : pr Gd (aeval (linT L) Q) f =
      ∑ m ∈ T, (if Gd m then facS K m * MvPowerSeries.coeff m f else 0) • coeff m (aeval (linT L) Q) :=
    Finset.sum_subset Finset.subset_union_right fun m _ hm' => by rw [notMem_support_iff.1 hm', smul_zero]
  rw [h2]
  unfold pr
  calc ∑ n ∈ Q.support, (if Gd n then facS K n * MvPowerSeries.coeff n (MvPowerSeries.subst (linS Lk) f) else 0) • coeff n Q
      = ∑ n ∈ Q.support, ∑ m ∈ T, algebraMap K S (MvPowerSeries.coeff m f) *
          ((if Gd n then facS S n * coeff n (aeval (linP L) (monomial m (1 : S))) else 0) * coeff n Q) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [hc n hn, Algebra.smul_def]
        by_cases hg : Gd n
        · simp only [if_pos hg]
          rw [map_mul, map_sum, algebraMap_facS, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [map_mul, coeff_prod_linS]
          ring
        · simp only [if_neg hg]
          simp
    _ = ∑ m ∈ T, algebraMap K S (MvPowerSeries.coeff m f) *
          ((if Gd m then facS S m else 0) * coeff m (aeval (linT L) Q)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.mul_sum, hm m]
    _ = _ := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Algebra.smul_def]
        by_cases hg : Gd m
        · simp only [if_pos hg]
          rw [map_mul, algebraMap_facS]
          ring
        · simp only [if_neg hg]
          simp
end Formalism.L2.G.Pend
