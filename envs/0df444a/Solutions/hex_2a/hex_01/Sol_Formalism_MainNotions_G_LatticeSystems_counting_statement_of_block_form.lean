-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.counting_statement_of_block_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:25:28.812338+00:00
-- url     : https://prove2.me/submissions/5132d2af-a86e-4ca4-a28e-a9dac39c64a9

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_7d.hex_ce.Thm_Formalism_MainNotions_G_LatticeSystems_allLE
import Theorems.hex_bd.hex_d5.Thm_Formalism_MainNotions_G_LatticeSystems_sat_clause
import Theorems.hex_6d.hex_c3.Thm_Formalism_MainNotions_G_LatticeSystems_inj_clause
import Theorems.hex_9b.hex_00.Thm_Formalism_MainNotions_G_LatticeSystems_esymm_clause
import Theorems.hex_d7.hex_fa.Thm_Formalism_MainNotions_G_LatticeSystems_walk_clause
import Theorems.hex_69.hex_29.Thm_Formalism_MainNotions_G_LatticeSystems_kp_p_ne_zero
import Theorems.hex_30.hex_1d.Thm_P2M_Formalism_MainNotions_G_LatticeSystems_kappa_nonneg__aa089eac1f2c
import Theorems.hex_cb.hex_f5.Thm_Formalism_MainNotions_G_LatticeSystems_exponent_condition_holds
import Theorems.hex_70.hex_a1.Thm_Formalism_MainNotions_G_LatticeSystems_lengthFromAllBut
import Theorems.hex_88.hex_05.Thm_Formalism_MainNotions_G_LatticeSystems_esymmOn_nonneg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_09.hex_5d.Thm_Formalism_G0_ManyOrbitsP_allBut_mono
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (D : Formalism.BasicNotions.D7) (G : GAtP p) (hA : admitted D G) (hR : RemainingCountingStatement G)
    (hfin : Module.Finite G.O G.Mna) (hfree : Fin G.P.nV → Module.Free G.O G.Mna) : Conclusion1 D G := by
  intro VV t Sv Dd cStar S m κ hm hS hLP M d N τ
  have hthm : ∀ β : ℕ, AllButLE (p : G.O) M N
      ⌊(d : ℝ) * (m : ℝ) ^ (β + 1) * esymmOn VV κ (β + 1)⌋₊ (τ + β * S) := by
    intro β
    rcases VV.eq_empty_or_nonempty with hE | ⟨v0, hv0⟩
    · refine ManyOrbitsP.allBut_mono (allLE G VV m Sv M) (Nat.zero_le _) ?_
      rw [hE]; simp
    · exact walk_clause G (yEnd G) (fun _ _ => rfl) (exponent_condition_holds D G) VV t Sv Dd S m κ
        (G.P.setting v0).w_sq hm hS (hR hA.1 hA.2.1 VV t Dd cStar κ ⟨v0, hv0⟩ hLP) β
  refine ⟨⟨hthm, allLE G VV m Sv M⟩, fun hSig => ?_⟩
  intro Sig Nst
  have hκ : ∀ v ∈ VV, 0 ≤ κ v := fun v hv => kappa_nonneg' G v (t v) Dd cStar (κ v) (hLP v hv)
  have hs0 : 0 ≤ Sig := mul_nonneg (Nat.cast_nonneg m) (Finset.sum_nonneg hκ)
  refine ⟨fun β => esymm_clause VV κ hκ m d (β + 1), ?_, fun M' hM' =>
    ⟨sat_clause _ N M M' hM', inj_clause Nst M M' hM'.1, fun Y _ _ K Z hZ =>
      (Submodule.map_mono (inf_le_left.trans inf_le_left)).trans hZ⟩⟩
  rcases VV.eq_empty_or_nonempty with hE | ⟨v0, hv0⟩
  · have hτ : τ = 0 := by simp [τ, tau, hE]
    have htop : Submodule.comap M.subtype Nst = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨x, hx⟩ -
      refine ⟨?_, ?_⟩
      · apply Submodule.subset_span
        simp only [Set.mem_iUnion]
        exact ⟨∅, by simp, x, hx, by simp [monoN, hE]⟩
      · show x ∈ Ideal.span {(p : G.O) ^ τ} • M
        rw [hτ, pow_zero, Ideal.span_singleton_one, Submodule.top_smul]
        exact hx
    refine ⟨0, ?_, ?_⟩
    · rw [htop]
      simp
    · have : (0 : ℝ) ≤ (d : ℝ) * τ + 2 * S * Sig * d := by positivity
      simpa using mul_nonneg (Nat.cast_nonneg _) this
  · have hp0 : (p : G.O) ≠ 0 := by
      intro h0
      exact kp_p_ne_zero G v0 (by rw [h0, map_zero])
    have hfr : Module.Free G.O G.Mna := hfree v0
    refine lengthFromAllBut (p : G.O) hp0 M N d rfl τ S VV.card Sig hs0 hSig ?_ ?_
    · intro β _
      obtain ⟨C, hCM, hcard, hx⟩ := hthm β
      refine ⟨C, hCM, ?_, hx⟩
      have h0 : (0 : ℝ) ≤ (d : ℝ) * (m : ℝ) ^ (β + 1) * esymmOn VV κ (β + 1) :=
        mul_nonneg (by positivity) (esymmOn_nonneg VV κ hκ _)
      have hf : (1 : ℝ) ≤ (β + 1).factorial := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hpw : 0 ≤ (d : ℝ) * Sig ^ (β + 1) := by positivity
      calc (C.card : ℝ) ≤ (⌊(d : ℝ) * (m : ℝ) ^ (β + 1) * esymmOn VV κ (β + 1)⌋₊ : ℝ) := by
            exact_mod_cast hcard
        _ ≤ (d : ℝ) * (m : ℝ) ^ (β + 1) * esymmOn VV κ (β + 1) := Nat.floor_le h0
        _ ≤ (d : ℝ) * Sig ^ (β + 1) / ((β + 1).factorial : ℝ) := esymm_clause VV κ hκ m d (β + 1)
        _ ≤ (d : ℝ) * Sig ^ (β + 1) := div_le_self hpw hf
    · refine ManyOrbitsP.allBut_mono (allLE G VV m Sv M) le_rfl ?_
      calc ∑ v ∈ VV, Sv v ≤ ∑ _v ∈ VV, S := Finset.sum_le_sum hS
        _ = VV.card * S := by simp
end Formalism.MainNotions.G.LatticeSystems
