-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.digit_identity_of_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:05:15.935148+00:00
-- url     : https://prove2.me/submissions/d2727f6d-5fe4-41d3-bfa5-85dc8da85a6d

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_61.hex_8c.Thm_Formalism_MainNotions_G_Joints_vK_zero
import Theorems.hex_c1.hex_f5.Thm_Formalism_MainNotions_G_Joints_geQ_vK_pow_mul
import Theorems.hex_a9.hex_fe.Thm_Formalism_MainNotions_G_Joints_rat_padicGe_cast
import Theorems.hex_c6.hex_45.Thm_Formalism_MainNotions_G_Joints_geQ_top
import Theorems.hex_a8.hex_54.Thm_Formalism_MainNotions_G_Joints_binomComb_onFinset
import Theorems.hex_a9.hex_ce.Thm_Formalism_MainNotions_G_Joints_gamDig_one_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open Formalism.MainNotions.G MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : Formalism.MainNotions.CovariantDegrees.FactorialUnitDecomposition D) : Formalism.MainNotions.PlaneGramData.adm5 D := by
  intro p O _ _ _ _ hset g r rho hrho
  obtain ⟨⟨S⟩, n', hG⟩ := hset
  have hp := hG.prime
  have h5 := hG.five_le
  have hK : CharZero (KK O) := charZero_of_injective_algebraMap (IsFractionRing.injective O (KK O))
  obtain ⟨hA, hB⟩ := h p hp h5
  rcases g with _ | t
  · have hr : rho = fun _ => 0 := by
      funext a
      have := hrho a
      simpa using this
    subst hr
    simp only [pow_zero, gamDig_one_zero]
    refine ⟨fun be => by simp, fun be => by simp, fun c _ ε => ?_⟩
    obtain ⟨lam, hsup, hlam⟩ := binomComb_onFinset (O := O) ({0} : Finset (Fin r → ℕ)) (fun _ => 1)
    refine ⟨lam, fun m hm => ?_, fun be => ?_⟩
    · have := Finset.mem_singleton.1 (hsup hm)
      subst this
      simp
    · rw [hlam be]
      have : ((if ε = true then ((1 : ℚ) : KK O) else ((1 : ℚ) : KK O)⁻¹) -
          ∑ m ∈ ({0} : Finset (Fin r → ℕ)), algebraMap O (KK O) 1 * ∏ a, (((be a).choose (m a) : ℕ) : KK O)) = 0 := by
        cases ε <;> simp
      rw [this, vK_zero]
      exact geQ_top _
  · obtain ⟨hU, _, hQ⟩ := hB (Fin r) (fun _ => t) rho hrho
    have hlet : ∀ (be : Fin r → ℕ) (a : Fin r), ((rho a + p ^ (t + 1) * be a).factorial : ℚ) =
        (((rho a).factorial : ℚ) * ((be a).factorial : ℚ) * ((p ^ (t + 1)).factorial : ℚ) ^ (be a)) *
          (cUnit (p ^ (t + 1)) (be a) * dUnit (p ^ (t + 1)) (be a) (rho a)) := by
      intro be a
      rw [hA t (rho a) (be a) (hrho a)]; ring
    refine ⟨fun be => ?_, hU, fun c _ ε => ?_⟩
    · rw [Finset.prod_congr rfl (fun a _ => hlet be a)]
      simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Formalism.MainNotions.PlaneGramData.gamDig]
      ring
    · have hquot : ∀ be : Fin r → ℕ,
          ((∏ k, (((rho k + p ^ (t + 1) * be k).factorial : ℕ) : ℚ)) /
            (∏ k, ((rho k).factorial : ℚ) * ((be k).factorial : ℚ) * ((p ^ (t + 1)).factorial : ℚ) ^ (be k))) =
          Formalism.MainNotions.PlaneGramData.gamDig (p ^ (t + 1)) rho be := by
        intro be
        rw [Finset.prod_congr rfl (fun a _ => hlet be a), Finset.prod_mul_distrib]
        have hne : (∏ k, ((rho k).factorial : ℚ) * ((be k).factorial : ℚ) *
            ((p ^ (t + 1)).factorial : ℚ) ^ (be k)) ≠ 0 := by
          refine Finset.prod_ne_zero_iff.2 fun k _ => ?_
          have h1 : ((rho k).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
          have h2 : ((be k).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
          have h3 : ((p ^ (t + 1)).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
          exact mul_ne_zero (mul_ne_zero h1 h2) (pow_ne_zero _ h3)
        rw [mul_div_cancel_left₀ _ hne]
        rfl
      obtain ⟨T, q, hT, hq⟩ := hQ (!ε) c
      have hex : ∀ j, ∃ o : O, j ∈ T → ((q j : ℚ) : KK O) = algebraMap O (KK O) o := by
        intro j
        by_cases hj : j ∈ T
        · obtain ⟨o, ho⟩ := rat_padicGe_cast hp S (q j) 0 (by simpa using (hT j hj).2)
          exact ⟨o, fun _ => by simpa using ho⟩
        · exact ⟨0, fun h => absurd h hj⟩
      choose o ho using hex
      obtain ⟨lam, hsup, hlam⟩ := binomComb_onFinset (O := O) T o
      refine ⟨lam, fun m hm => (hT m (hsup hm)).1, fun be => ?_⟩
      have hqb := hq be
      simp only [hquot] at hqb
      obtain ⟨z, hz⟩ := rat_padicGe_cast hp S _ c hqb
      have hsum : Formalism.MainNotions.PlaneGramData.binomComb (K := KK O) lam be =
          ((∑ j ∈ T, q j * ∏ k, ((be k).choose (j k) : ℚ) : ℚ) : KK O) := by
        rw [hlam be]
        push_cast
        exact Finset.sum_congr rfl fun j hj => by rw [ho j hj]
      have heq : ((if ε = true then ((Formalism.MainNotions.PlaneGramData.gamDig (p ^ (t + 1)) rho be : ℚ) : KK O)
            else ((Formalism.MainNotions.PlaneGramData.gamDig (p ^ (t + 1)) rho be : ℚ) : KK O)⁻¹) -
          Formalism.MainNotions.PlaneGramData.binomComb (K := KK O) lam be) = (p : KK O) ^ c * algebraMap O (KK O) z := by
        rw [← hz, hsum]
        cases ε <;> simp
      rw [heq]
      exact geQ_vK_pow_mul S c z
end Formalism.MainNotions.G.Joints
