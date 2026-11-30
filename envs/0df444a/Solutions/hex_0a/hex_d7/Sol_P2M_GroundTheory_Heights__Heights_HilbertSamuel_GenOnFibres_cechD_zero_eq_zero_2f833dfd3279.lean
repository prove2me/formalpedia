-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cechD_zero_eq_zero_2f833dfd3279
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:22:06.630738+00:00
-- url     : https://prove2.me/submissions/3d52993f-7dc1-4567-8308-ba713784ab5e

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable (S : Type) [CommRing S]
variable {S}
variable [LinearOrder K] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
theorem _root_.solution {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] (z : KH.CechC S ι M 0)
    (I : KH.Cell K ι 1)
    (hz : ∀ J J' : KH.Cell K ι 0, (∀ k, J.1 k ⊆ I.1 k) → (∀ k, J'.1 k ⊆ I.1 k) →
      KH.cellRes S M J.1 I.1 (z J) = KH.cellRes S M J'.1 I.1 (z J')) :
    KH.cechD S ι M 0 z I = 0 := by
  have hne : ∀ k, (I.1 k).Nonempty := I.2.1
  have hsum : ∑ k, ((I.1 k).card - 1) = 1 := I.2.2
  obtain ⟨k0, hk0ne⟩ : ∃ k0, (I.1 k0).card - 1 ≠ 0 := by
    by_contra hc
    push_neg at hc
    rw [Finset.sum_eq_zero fun k _ => hc k] at hsum
    exact absurd hsum (by norm_num)
  have hsplit := Finset.add_sum_erase Finset.univ (fun k => (I.1 k).card - 1) (Finset.mem_univ k0)
  rw [hsum] at hsplit
  replace hsplit : (I.1 k0).card - 1 + ∑ k ∈ Finset.univ.erase k0, ((I.1 k).card - 1) = 1 := hsplit
  have hk0 := Finset.card_pos.mpr (hne k0)
  have hrest0 : ∑ k ∈ Finset.univ.erase k0, ((I.1 k).card - 1) = 0 := by
    by_contra h
    have : 1 ≤ ∑ k ∈ Finset.univ.erase k0, ((I.1 k).card - 1) := Nat.one_le_iff_ne_zero.mpr h
    omega
  have hrest : ∀ k ≠ k0, (I.1 k).card = 1 := by
    intro k hk
    have h1 := (Finset.sum_eq_zero_iff.mp hrest0) k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
    have h2 := Finset.card_pos.mpr (hne k)
    omega
  have h2 : (I.1 k0).card = 2 := by
    omega
  obtain ⟨i1, i2, hlt, hI⟩ : ∃ i1 i2, i1 < i2 ∧ I.1 k0 = {i1, i2} := by
    obtain ⟨a, b, hab, h⟩ := Finset.card_eq_two.mp h2
    rcases lt_or_gt_of_ne hab with h' | h'
    · exact ⟨a, b, h', h⟩
    · exact ⟨b, a, h', by rw [h, Finset.pair_comm]⟩
  have hface : ∀ i ∈ I.1 k0, (∀ l, (Function.update I.1 k0 ((I.1 k0).erase i) l).Nonempty) ∧
      ∑ l, ((Function.update I.1 k0 ((I.1 k0).erase i) l).card - 1) = 0 := by
    intro i hi
    have hc : ((I.1 k0).erase i).card = 1 := by rw [Finset.card_erase_of_mem hi, h2]
    refine ⟨fun l => ?_, Finset.sum_eq_zero fun l _ => ?_⟩
    · by_cases hl : l = k0
      · subst hl
        rw [Function.update_self]
        exact Finset.card_pos.mp (by omega)
      · rw [Function.update_of_ne hl]
        exact hne l
    · by_cases hl : l = k0
      · subst hl
        rw [Function.update_self, hc]
        rfl
      · rw [Function.update_of_ne hl, hrest l hl]
        rfl
  have hsub : ∀ i l, Function.update I.1 k0 ((I.1 k0).erase i) l ⊆ I.1 l := by
    intro i l
    by_cases hl : l = k0
    · subst hl
      rw [Function.update_self]
      exact Finset.erase_subset _ _
    · rw [Function.update_of_ne hl]
  have hsumsign : ∑ l ∈ Finset.univ.filter (· < k0), ((I.1 l).card - 1) = 0 :=
    Finset.sum_eq_zero fun l hl => by rw [hrest l (ne_of_lt (Finset.mem_filter.mp hl).2)]; rfl
  have hs : KH.faceSign I.1 k0 i1 + KH.faceSign I.1 k0 i2 = 0 := by
    have f1 : (({i1, i2} : Finset (ι k0)).filter (· < i1)).card = 0 := by
      simp [Finset.filter_insert, Finset.filter_singleton, not_lt.mpr hlt.le, hlt.le]
    have f2 : (({i1, i2} : Finset (ι k0)).filter (· < i2)).card = 1 := by
      simp [Finset.filter_insert, Finset.filter_singleton, hlt]
    simp only [KH.faceSign, hsumsign, hI, add_zero, f1, f2]
    norm_num
  have hi1 : i1 ∈ I.1 k0 := by rw [hI]; simp
  have hi2 : i2 ∈ I.1 k0 := by rw [hI]; simp
  have e : KH.cellRes S M (Function.update I.1 k0 ((I.1 k0).erase i1)) I.1 (z ⟨_, hface i1 hi1⟩) =
      KH.cellRes S M (Function.update I.1 k0 ((I.1 k0).erase i2)) I.1 (z ⟨_, hface i2 hi2⟩) :=
    hz ⟨_, hface i1 hi1⟩ ⟨_, hface i2 hi2⟩ (hsub i1) (hsub i2)
  show (KH.cechD S ι M 0 z) I = 0
  rw [KH.cechD]
  erw [LinearMap.pi_apply]
  simp only [LinearMap.sum_apply]
  rw [Finset.sum_eq_single k0]
  · rw [Finset.sum_eq_add_of_mem i1 i2 hi1 hi2 (ne_of_lt hlt)]
    · rw [dif_pos (hface i1 hi1), dif_pos (hface i2 hi2)]
      show KH.faceSign I.1 k0 i1 • KH.cellRes S M (Function.update I.1 k0 ((I.1 k0).erase i1)) I.1
          (z ⟨_, hface i1 hi1⟩) + KH.faceSign I.1 k0 i2 • KH.cellRes S M
          (Function.update I.1 k0 ((I.1 k0).erase i2)) I.1 (z ⟨_, hface i2 hi2⟩) = 0
      rw [e, ← add_smul, hs, zero_smul]
    · intro i hi hne'
      rw [hI] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact absurd rfl hne'.1
      · exact absurd rfl hne'.2
  · intro k _ hk
    refine Finset.sum_eq_zero fun i hi => ?_
    split_ifs with hc
    · exfalso
      obtain ⟨hn, -⟩ := hc
      have h3 := hn k
      rw [Function.update_self] at h3
      have h4 := Finset.card_erase_of_mem hi
      rw [hrest k hk] at h4
      have h5 := Finset.card_pos.mpr h3
      omega
    · rfl
  · intro h
    exact absurd (Finset.mem_univ k0) h
end GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
