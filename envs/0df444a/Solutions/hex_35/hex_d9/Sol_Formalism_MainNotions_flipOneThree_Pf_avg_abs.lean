-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.avg_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:32:01.011611+00:00
-- url     : https://prove2.me/submissions/b42c0476-14bb-4f60-a5d5-daa7208ac00a

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_83.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensityNumericalFacts
import Theorems.hex_99.hex_8c.Thm_Formalism_MainNotions_flipOneThree_Pf_sum_map_le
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] (SaP SbP Sa Sb : Finset ℕ) (J : ℕ)
    (kf kx : (ι → ℕ) → (ι → ℕ) → ℝ) (q : ℕ → ℕ → ℕ → ℝ) (hq : ∀ A B j, 0 ≤ q A B j) (hkf : ∀ A B, 0 ≤ kf A B)
    (hkey : ∀ A ∈ Fintype.piFinset (fun _ : ι => SaP), ∀ B ∈ Fintype.piFinset (fun _ : ι => SbP),
      ∑ j ∈ Fintype.piFinset (fun _ : ι => Finset.range (J + 1)),
        kf (fun s => A s - j s) (fun s => B s - j s) * ∏ s, q (A s) (B s) (j s) ≤ kx A B)
    (hsa : ∀ a ∈ Sa, ∀ j ≤ J, a + j ∈ SaP) (hsb : ∀ b ∈ Sb, ∀ j ≤ J, b + j ∈ SbP)
    (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδ : ∀ al ∈ Sa, ∀ be ∈ Sb, δ ≤ ∑ j ∈ Finset.range (J + 1), q (al + j) (be + j) j)
    (hcard : (SaP.card : ℝ) ^ Fintype.card ι * (SbP.card : ℝ) ^ Fintype.card ι ≤
      2 * δ ^ Fintype.card ι * ((Sa.card : ℝ) ^ Fintype.card ι * (Sb.card : ℝ) ^ Fintype.card ι))
    (hpa : 0 < SaP.card) (hpb : 0 < SbP.card) :
    meanN Sa Sb kf ≤ 2 * meanN SaP SbP kx := by
  set SJ := Fintype.piFinset (fun _ : ι => Finset.range (J + 1)) with hSJ
  set SA := Fintype.piFinset (fun _ : ι => SaP) with hSA
  set SB := Fintype.piFinset (fun _ : ι => SbP) with hSB
  set Ta := Fintype.piFinset (fun _ : ι => Sa) with hTa
  set Tb := Fintype.piFinset (fun _ : ι => Sb) with hTb
  let F : (ι → ℕ) → (ι → ℕ) → (ι → ℕ) → ℝ := fun A B j =>
    kf (fun s => A s - j s) (fun s => B s - j s) * ∏ s, q (A s) (B s) (j s)
  have hFnn : ∀ A B j, 0 ≤ F A B j := fun A B j =>
    mul_nonneg (hkf _ _) (Finset.prod_nonneg fun s _ => hq _ _ _)
  have h1 : ∑ A ∈ SA, ∑ B ∈ SB, ∑ j ∈ SJ, F A B j ≤ ∑ A ∈ SA, ∑ B ∈ SB, kx A B :=
    Finset.sum_le_sum fun A hA => Finset.sum_le_sum fun B hB => hkey A hA B hB
  have h2 : ∑ al ∈ Ta, ∑ be ∈ Tb, ∑ j ∈ SJ, F (al + j) (be + j) j ≤ ∑ A ∈ SA, ∑ B ∈ SB, ∑ j ∈ SJ, F A B j := by
    have e1 : ∑ al ∈ Ta, ∑ be ∈ Tb, ∑ j ∈ SJ, F (al + j) (be + j) j =
        ∑ j ∈ SJ, ∑ al ∈ Ta, ∑ be ∈ Tb, F (al + j) (be + j) j := by
      calc _ = ∑ al ∈ Ta, ∑ j ∈ SJ, ∑ be ∈ Tb, F (al + j) (be + j) j :=
            Finset.sum_congr rfl fun al _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    have e2 : ∑ A ∈ SA, ∑ B ∈ SB, ∑ j ∈ SJ, F A B j = ∑ j ∈ SJ, ∑ A ∈ SA, ∑ B ∈ SB, F A B j := by
      calc _ = ∑ A ∈ SA, ∑ j ∈ SJ, ∑ B ∈ SB, F A B j := Finset.sum_congr rfl fun A _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [e1, e2]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' : ∀ s, j s ≤ J := fun s => by
      have := (Fintype.mem_piFinset.1 hj) s
      exact Nat.lt_succ_iff.1 (Finset.mem_range.1 this)
    have hmapA : ∀ al ∈ Ta, al + j ∈ SA := fun al hal =>
      Fintype.mem_piFinset.2 fun s => hsa _ ((Fintype.mem_piFinset.1 hal) s) _ (hj' s)
    have hmapB : ∀ be ∈ Tb, be + j ∈ SB := fun be hbe =>
      Fintype.mem_piFinset.2 fun s => hsb _ ((Fintype.mem_piFinset.1 hbe) s) _ (hj' s)
    calc ∑ al ∈ Ta, ∑ be ∈ Tb, F (al + j) (be + j) j
        ≤ ∑ al ∈ Ta, ∑ B ∈ SB, F (al + j) B j := Finset.sum_le_sum fun al _ =>
          sum_map_le Tb SB (fun be => be + j) (fun x _ y _ h => add_right_cancel h) hmapB
            (fun B => F (al + j) B j) (fun _ _ => hFnn _ _ _)
      _ ≤ ∑ A ∈ SA, ∑ B ∈ SB, F A B j :=
          sum_map_le Ta SA (fun al => al + j) (fun x _ y _ h => add_right_cancel h) hmapA
            (fun A => ∑ B ∈ SB, F A B j) (fun _ _ => Finset.sum_nonneg fun _ _ => hFnn _ _ _)
  have h3 : ∀ al ∈ Ta, ∀ be ∈ Tb, δ ^ Fintype.card ι * kf al be ≤ ∑ j ∈ SJ, F (al + j) (be + j) j := by
    intro al hal be hbe
    have e : ∀ j : ι → ℕ, F (al + j) (be + j) j = kf al be * ∏ s, q (al s + j s) (be s + j s) (j s) := by
      intro j
      simp only [F, Pi.add_apply, Nat.add_sub_cancel]
    simp only [e]
    rw [← Finset.mul_sum, hSJ,
      ← Finset.prod_univ_sum (fun _ : ι => Finset.range (J + 1)) (fun s j => q (al s + j) (be s + j) j), mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hkf _ _)
    calc δ ^ Fintype.card ι = ∏ _s : ι, δ := by rw [Finset.prod_const, Finset.card_univ]
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => hδ0) fun s _ =>
        hδ (al s) ((Fintype.mem_piFinset.1 hal) s) (be s) ((Fintype.mem_piFinset.1 hbe) s)
  have h4 : δ ^ Fintype.card ι * ∑ al ∈ Ta, ∑ be ∈ Tb, kf al be ≤ ∑ A ∈ SA, ∑ B ∈ SB, kx A B := by
    refine le_trans ?_ (le_trans h2 h1)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun al hal => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun be hbe => h3 al hal be hbe
  unfold meanN
  set s := ∑ al ∈ Ta, ∑ be ∈ Tb, kf al be with hs
  set x := ∑ A ∈ SA, ∑ B ∈ SB, kx A B with hx
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hkf _ _
  have hx0 : 0 ≤ x := le_trans (mul_nonneg (pow_nonneg hδ0 _) hs0) h4
  set u := (Sa.card : ℝ) ^ Fintype.card ι * (Sb.card : ℝ) ^ Fintype.card ι with hu
  set v := (SaP.card : ℝ) ^ Fintype.card ι * (SbP.card : ℝ) ^ Fintype.card ι with hv
  have hv0 : 0 < v := mul_pos (pow_pos (by exact_mod_cast hpa) _) (pow_pos (by exact_mod_cast hpb) _)
  have hu0 : 0 ≤ u := by positivity
  rcases eq_or_lt_of_le hu0 with hu' | hu'
  · rw [← hu', div_zero]; positivity
  · rw [div_le_iff₀ hu', ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hv0]
    calc s * v ≤ s * (2 * δ ^ Fintype.card ι * u) := mul_le_mul_of_nonneg_left hcard hs0
      _ = 2 * (δ ^ Fintype.card ι * s) * u := by ring
      _ ≤ 2 * x * u := by gcongr
end Formalism.MainNotions.flipOneThree.Pf
