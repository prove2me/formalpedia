-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.branching_interlacing_pairs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:11:31.733429+00:00
-- url     : https://prove2.me/submissions/c6c024a5-ff35-429c-88ac-028ea256cd34

import Mathlib
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b5.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_BranchingInterlacingPairs
import Theorems.hex_96.hex_2e.Thm_Formalism_MainNotions_UnusedSlot33_BernoulliSums_bern_nonneg
import Theorems.hex_8c.hex_1c.Thm_Formalism_MainNotions_UnusedSlot33_BernoulliSums_sum_bern
import Theorems.hex_5b.hex_91.Thm_Formalism_MainNotions_UnusedSlot33_BernoulliSums_sum_bern_var
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_ae.hex_09.Thm_Formalism_HC_Frame_card_A
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Finset
open BernoulliSums
open Classical
namespace Formalism.MainNotions.UnusedSlot33
theorem _root_.solution (D : D7) (sc : Scale) : Conclusion6 D sc := by
  intro δ hδ0 hδ1 hδn β BAD _ hbad P hp ω hP hω
  set n : ℕ := Fintype.card (HH D) with hndef
  have hn : ((n : ℕ) : ℝ) = (D.R.n : ℝ) := by
    rw [hndef]
    first
      | exact_mod_cast Formalism.HC.Frame.card_A (φ := D.R.toFrame)
      | exact_mod_cast Formalism.HC.Frame.card_A D.R.toFrame
      | (rw [Formalism.HC.Frame.card_A]; rfl)
  rw [← hn] at hδn ⊢
  have hnpos : (0 : ℝ) < n := by nlinarith
  have hbern0 : ∀ T : Finset (HH D), 0 ≤ bern δ T := fun T => bern_nonneg hδ0.le hδ1 T
  have hsum1 : ∑ T : Finset (HH D), bern δ T = 1 := sum_bern δ
  have hvar := sum_bern_var (α := HH D) δ
  rw [← hndef] at hvar
  set B : ℝ := 4 * β * δ * n * ∑ p ∈ P, ω p with hB
  by_contra hcon
  push_neg at hcon

  have hper : ∀ p ∈ P, ∑ T : Finset (HH D),
      bern δ T * ((T.filter (fun t => BAD (hp p) t T)).card : ℝ) ≤ n * (β * δ) := by
    intro p hpP
    have hc : ∀ T : Finset (HH D), bern δ T * ((T.filter (fun t => BAD (hp p) t T)).card : ℝ) =
        ∑ t : HH D, if t ∈ T ∧ BAD (hp p) t T then bern δ T else 0 := by
      intro T
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have : (Finset.univ.filter fun t => t ∈ T ∧ BAD (hp p) t T) = T.filter (fun t => BAD (hp p) t T) := by
        ext t; simp
      rw [this, mul_comm]
    calc ∑ T : Finset (HH D), bern δ T * ((T.filter (fun t => BAD (hp p) t T)).card : ℝ)
        = ∑ T : Finset (HH D), ∑ t : HH D, (if t ∈ T ∧ BAD (hp p) t T then bern δ T else 0) :=
          Finset.sum_congr rfl fun T _ => hc T
      _ = ∑ t : HH D, ∑ T : Finset (HH D), (if t ∈ T ∧ BAD (hp p) t T then bern δ T else 0) :=
          Finset.sum_comm
      _ ≤ ∑ _t : HH D, β * δ :=
          Finset.sum_le_sum fun t _ => by convert hbad (hp p) (hP p hpP) t
      _ = n * (β * δ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  set Y : Finset (HH D) → ℝ := fun T =>
    ∑ p ∈ P, ω p * ((T.filter (fun t => BAD (hp p) t T)).card : ℝ) with hY
  have hY0 : ∀ T, 0 ≤ Y T := fun T =>
    Finset.sum_nonneg fun p hpP => mul_nonneg (hω p hpP) (Nat.cast_nonneg _)
  have hEY : ∑ T : Finset (HH D), bern δ T * Y T ≤ n * (β * δ) * ∑ p ∈ P, ω p := by
    calc ∑ T : Finset (HH D), bern δ T * Y T
        = ∑ p ∈ P, ω p * ∑ T : Finset (HH D),
            bern δ T * ((T.filter (fun t => BAD (hp p) t T)).card : ℝ) := by
          simp only [hY, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun T _ => by ring
      _ ≤ ∑ p ∈ P, ω p * (n * (β * δ)) :=
          Finset.sum_le_sum fun p hpP => mul_le_mul_of_nonneg_left (hper p hpP) (hω p hpP)
      _ = n * (β * δ) * ∑ p ∈ P, ω p := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
  have hEY0 : 0 ≤ ∑ T : Finset (HH D), bern δ T * Y T :=
    Finset.sum_nonneg fun T _ => mul_nonneg (hbern0 T) (hY0 T)

  let good : Finset (HH D) → Prop := fun T => δ * n / 2 ≤ T.card ∧ (T.card : ℝ) ≤ 2 * δ * n
  have hq : 0 < (δ * n) ^ 2 := by positivity
  have hcheb : ∀ T : Finset (HH D), (if good T then (0 : ℝ) else bern δ T) ≤
      bern δ T * ((n * δ - T.card) ^ 2 * (4 / (δ * n) ^ 2)) := by
    intro T
    split_ifs with hg
    · exact mul_nonneg (hbern0 T) (mul_nonneg (sq_nonneg _) (by positivity))
    · have h1 : (δ * n) ^ 2 ≤ 4 * (n * δ - T.card) ^ 2 := by
        simp only [good, not_and_or, not_le] at hg
        rcases hg with h | h
        · nlinarith
        · nlinarith
      calc bern δ T = bern δ T * 1 := (mul_one _).symm
        _ ≤ bern δ T * ((n * δ - T.card) ^ 2 * (4 / (δ * n) ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (hbern0 T)
          rw [mul_div_assoc', le_div_iff₀ hq]
          linarith
  have hbad_le : ∑ T : Finset (HH D), (if good T then (0 : ℝ) else bern δ T) ≤ 1 / 4 := by
    calc ∑ T : Finset (HH D), (if good T then (0 : ℝ) else bern δ T)
        ≤ ∑ T : Finset (HH D), bern δ T * ((n * δ - T.card) ^ 2 * (4 / (δ * n) ^ 2)) :=
          Finset.sum_le_sum fun T _ => hcheb T
      _ = (n * δ * (1 - δ)) * (4 / (δ * n) ^ 2) := by
          rw [← hvar, Finset.sum_mul]
          exact Finset.sum_congr rfl fun T _ => by ring
      _ ≤ 1 / 4 := by
          rw [mul_div_assoc', div_le_iff₀ hq]
          nlinarith [mul_le_mul_of_nonneg_left hδn (by positivity : (0 : ℝ) ≤ δ * n),
            mul_nonneg (mul_nonneg hδ0.le hδ0.le) hnpos.le]
  have hsplit : ∑ T : Finset (HH D), (if good T then bern δ T else 0) +
      ∑ T : Finset (HH D), (if good T then (0 : ℝ) else bern δ T) = 1 := by
    rw [← Finset.sum_add_distrib, ← hsum1]
    exact Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
  obtain ⟨T0, -, hT0⟩ : ∃ T0 ∈ (Finset.univ : Finset (Finset (HH D))),
      (0 : ℝ) < (if good T0 then bern δ T0 else 0) := by
    by_contra hne
    push_neg at hne
    have : ∑ T : Finset (HH D), (if good T then bern δ T else 0) ≤ 0 := Finset.sum_nonpos hne
    linarith
  have hgood0 : good T0 := by
    by_contra hg
    rw [if_neg hg] at hT0
    exact lt_irrefl _ hT0
  rw [if_pos hgood0] at hT0
  have hlow : B * ∑ T : Finset (HH D), (if good T then bern δ T else 0) <
      ∑ T : Finset (HH D), bern δ T * Y T := by
    calc B * ∑ T : Finset (HH D), (if good T then bern δ T else 0)
        = ∑ T : Finset (HH D), (if good T then bern δ T * B else 0) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
      _ < ∑ T : Finset (HH D), (if good T then bern δ T * Y T else 0) := by
          apply Finset.sum_lt_sum
          · intro T _
            split_ifs with hg
            · exact mul_le_mul_of_nonneg_left (hcon T hg.1 hg.2).le (hbern0 T)
            · exact le_refl _
          · refine ⟨T0, Finset.mem_univ _, ?_⟩
            rw [if_pos hgood0, if_pos hgood0]
            exact mul_lt_mul_of_pos_left (hcon T0 hgood0.1 hgood0.2) hT0
      _ ≤ ∑ T : Finset (HH D), bern δ T * Y T := by
          apply Finset.sum_le_sum
          intro T _
          split_ifs
          · exact le_refl _
          · exact mul_nonneg (hbern0 T) (hY0 T)
  have hB0 : 0 ≤ B := by rw [hB]; linarith
  nlinarith [mul_le_mul_of_nonneg_left (show (3 : ℝ) / 4 ≤ ∑ T : Finset (HH D), (if good T then bern δ T else 0) by linarith) hB0]
end Formalism.MainNotions.UnusedSlot33
