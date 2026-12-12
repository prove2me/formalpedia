-- Prove2me | Definitions.hex_89.hex_31.Def_MTightCornerChenListedResource
-- name    : MTightCornerChenListedResource
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:16:29.801497+00:00
-- url     : https://prove2.me/theorems/89318e1c-4050-5a37-bae3-513896ce85b6
-- title:
--   Matroid prophet module Submission.TightCorner.ChenListedResource
-- statement:
--   Module `Submission.TightCorner.ChenListedResource` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenListedResource.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_aa.hex_6d.Def_MTightCornerChenFocalMasks
import Definitions.hex_35.hex_a1.Def_MTightCornerFloodBasic
import Definitions.hex_43.hex_9c.Def_MTightCornerGhostTail
import Definitions.hex_be.hex_95.Def_MTightCornerDoubleRank
import Definitions.hex_2e.hex_1e.Def_MTightCornerChenFocalResourceM
import Definitions.hex_9b.hex_c0.Def_MTightCornerChenResidualExcessM
import Definitions.hex_3b.hex_17.Def_MOAIProbabilityMatroidProphetFocalTransferA
import Definitions.hex_cc.hex_80.Def_MOAIProbabilityMatroidProphetFocalTransferB

namespace TightCorner.ChenPolicy
open OAI.MatroidProphet OAI.MatroidProphet.MainAlgorithm OAI.MatroidProphet.Pivots Set

open TightCorner.Zen
set_option maxHeartbeats 1600000

noncomputable def listedMiss {n : ℕ} (M : Matroid (Fin n))
    (hE : M.E = univ) (d : MainMasks n) (w : Fin n → Option ℤ) (i : ℤ) (Y V : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact if i ∈ groups M d w then
    let j := (groups M d w).idxOf i
    let C := groupMask M d w d.C
    misses M hE kappa (groupMask M d w d.D) C j Y ((V : Set (Fin n)) ∪ C j)
  else ∅

/-- The certificate bounds even the cheapest adaptive proxy. The cost is
normalized in units of escaping labels, i.e. 9/8 units of resource. -/
noncomputable def proxyMiss {n : ℕ} (M : Matroid (Fin n))
    (hE : M.E = univ) (d : MainMasks n) (w : Fin n → Option ℤ) (i : ℤ) (Y : Finset (Fin n)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun V =>
    ((listedMiss M hE d w i Y V).card : ℝ) + 8/9 * (K : ℝ) * V.card

theorem proxyMiss_le {n : ℕ} (M : Matroid (Fin n))
    (hE : M.E = univ) (d : MainMasks n) (w : Fin n → Option ℤ) (i : ℤ) (Y V : Finset (Fin n)) :
    proxyMiss M hE d w i Y ≤ ((listedMiss M hE d w i Y V).card : ℝ) + 8/9 * (K : ℝ) * V.card :=
  Finset.inf'_le _ (Finset.mem_univ V)

/-- Pointwise resource bound in the true-group index, with charge to a family
fixed independently of the focal D/C draw, including draws that do not list the group. -/
theorem chen_listed_resource {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = univ)
    (w : Fin n → Option ℤ) (i : ℤ) (s : ChenDCTop n) (U Y : Finset (Fin n)) (hYU : Y ⊆ U)
    (o : {i // i ∉ U} → ChenDCSeed) (b b₀ : Fin U.card → ChenDCSeed)
    (hU : trueGroup M (masks (chenFocalSeed s U o b₀)) w i = U)
    (htrim : ∀ x ∈ Y, x ∉ Flood.pool M hE kappa U) :
    let d₀ := masks (chenFocalSeed s U o b₀)
    let r := focalReference M d₀ w i
    let j := focalIndex M d₀ w i
    let label := groupLabel U
    let Yloc := Finset.univ.filter (fun a => label a ∈ Y)
    let F := fun k : ℤ => guardedPath M hE kappa (groupMask M r w r.D) (groupMask M r w r.C) j (k/2)
    let L := fun _ : ParityWindow (activation (2*j+1)) 0 => (∅ : Set (Fin n))
    let Q := chenFixedRoleFamily M F L label Yloc
    let d := masks (chenFocalSeed s U o b)
    ((d.D ∩ Y).card : ℝ) ≤ (K : ℝ) * (d.C ∩ U).card +
      (mGen : ℝ) * ((d.D ∩ U).card / (kappa : ℝ)) + softErr Q b +
      (9/8) * proxyMiss M hE d w i Y := by
  classical
  intro d₀ r j label Yloc F L Q d
  have hk : 0 < kappa := by norm_num [kappa]
  unfold proxyMiss
  obtain ⟨V,_,hv⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun V => ((listedMiss M hE d w i Y V).card : ℝ) + 8/9 * (K : ℝ) * V.card)
  rw [hv]
  let A := d.D ∩ U
  let G := d.C ∩ U
  let T := d.T ∩ U
  have hd : d = focalMasks d₀ (trueGroup M d₀ w i) A G T := by
    rw [hU]
    exact chen_focal_masks_replace s U o b b₀
  have hA : A ⊆ trueGroup M d₀ w i := hU.symm ▸ Finset.inter_subset_right
  have hG : G ⊆ trueGroup M d₀ w i := hU.symm ▸ Finset.inter_subset_right
  have hT : T ⊆ trueGroup M d₀ w i := hU.symm ▸ Finset.inter_subset_right
  by_cases hne : A.Nonempty
  · let D := groupMask M d w d.D
    let C := groupMask M d w d.C
    have hD : D j = (A : Set (Fin n)) := by
      dsimp only [D]
      rw [hd]
      exact focal_group_mask M d₀ w i A G T d₀.D A hA hne hA
    have hC : C j = (G : Set (Fin n)) := by
      dsimp only [C]
      rw [hd]
      exact focal_group_mask M d₀ w i A G T d₀.C G hA hne hG
    have hF : guardedPath M hE kappa (dd D) (cc C) (2*j+1) = F := by
      funext k
      rw [double_guard M hE kappa hk]
      dsimp only [D,C]
      rw [hd]
      exact focal_incoming_path M hE kappa d₀ w i A G T hA hG hT hne (k/2)
    have hL : (fun a : ParityWindow (activation (2*j+1)) 0 =>
        lowerCompetition M hE kappa (dd D) (cc C) (fun _ => ∅) a.val.val (2*j+1)) = L := by
      funext a; exact no_comp _ _ _ _ _ _ _
    have hY : ∀ x ∈ Y, x ∉ M.closure ∅ := fun x hx hloop =>
      htrim x hx (densityExpansion_extensive M hE kappa U _ hloop)
    let W := misses M hE kappa D C j Y ((V : Set (Fin n)) ∪ C j)
    let P := Finset.univ.filter (fun l => groupLabel U l ∈ W)
    have hP : P.image (groupLabel U) ⊆ W := by
      intro x hx
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hl).2
    have hi : Function.Injective (groupLabel U) := fun _ _ h => U.equivFin.symm.injective (Subtype.ext h)
    have hcard : (P.card : ℝ) ≤ W.card := by
      exact_mod_cast (Finset.card_image_of_injective P hi).symm.le.trans (Finset.card_le_card hP)
    obtain ⟨J,hJ,herr⟩ := exists_aug_le Q b P
    let z := chenFocalSeed s U o (aug b J)
    have inside (b' : Fin U.card → ChenDCSeed) (l : Fin U.card) :
        (recordDBits (chenFocalSeed s U o b') (groupLabel U l),
         recordCBits (chenFocalSeed s U o b') (groupLabel U l)) = b' l := by
      have ha := chenFocalSeed_dc_inside s U o b' _ (groupLabel_mem U l)
      change _ = b' (U.equivFin (U.equivFin.symm l)) at ha
      simpa only [Equiv.apply_symm_apply] using ha
    have hd' (x : Fin n) (hx : x ∈ U) : x ∈ recordDMask z ↔ x ∈ d.D := by
      obtain ⟨l, rfl⟩ := exists_groupLabel U hx
      change _ ↔ groupLabel U l ∈ recordDMask (chenFocalSeed s U o b)
      simp only [z, recordDMask, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [show recordDBits (chenFocalSeed s U o (aug b J)) (groupLabel U l) = (aug b J l).1 from
        congrArg Prod.fst (inside _ _), show recordDBits (chenFocalSeed s U o b) (groupLabel U l) = (b l).1 from
        congrArg Prod.fst (inside _ _)]
      rfl
    have hcover (x : Fin n) (hx : x ∈ U) (hh : x ∈ d.C ∨ x ∈ W) : x ∈ recordCMask z := by
      obtain ⟨l, rfl⟩ := exists_groupLabel U hx
      simp only [z, recordCMask, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [show recordCBits (chenFocalSeed s U o (aug b J)) (groupLabel U l) = (aug b J l).2 from
        congrArg Prod.snd (inside _ _), aug_code]
      rcases hh with h | h
      · left
        have hraw : groupLabel U l ∈ liveC (chenFocalSeed s U o b) := (Finset.mem_sdiff.mp h).1
        have he : recordCBits (chenFocalSeed s U o b) (groupLabel U l) = (b l).2 := congrArg Prod.snd (inside _ _)
        rw [← he]; exact (Finset.mem_filter.mp hraw).2
      · exact Or.inr (hJ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    have hc := chen_focal_resourceM M hE s U Y hYU hY o (aug b J) (dd D) (cc C) (fun _ => ∅) (2*j+1) 0 (by
      rw [dd_odd,hD]
      intro x hx
      obtain ⟨hdx,hux⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_inter.mpr ⟨(hd' _ hux).mpr hdx,hux⟩) (by
      intro x hx hm
      rw [dd_odd,hD]
      rcases Finset.mem_union.mp hm with h | h
      · exact Or.inl (Finset.mem_inter.mpr ⟨(hd' _ (hYU hx)).mp h,hYU hx⟩)
      · exact Or.inr h) F L hF hL W (by
        rw [dd_odd]
        exact double_refund M hE kappa D C j hk Y ((V : Set (Fin n)) ∪ C j) _ subset_union_left
          (fun x hx => Or.inr (hcover x (hYU (Finset.mem_filter.mp hx).1) (Or.inr hx))))
    dsimp only at hc
    have hlisted : i ∈ groups M d w := by
      rw [hd, focal_listed_iff_nonempty M d₀ w i A G T hA]
      exact hne
    have hj : (groups M d w).idxOf i = j := by
      rw [hd, groups_focalMasks M d₀ w i A G T hA hne]
      rfl
    have hi' : (Y : Set (Fin n)) ∩ D j = ((d.D ∩ Y : Finset (Fin n)) : Set (Fin n)) := by
      rw [hD]
      ext x
      simp only [mem_inter_iff, Finset.mem_coe, A, Finset.mem_inter]
      exact ⟨fun ⟨h,hx,_⟩ => ⟨hx,h⟩,fun ⟨hx,h⟩ => ⟨h,hx,hYU h⟩⟩
    have hs := double_count M hE kappa hk D C j Y hY (by
      rw [nominalPath_baseline,hD]
      intro e he hbad
      exact htrim e he (Flood.pool_mono M hE kappa (Finset.coe_subset.mpr Finset.inter_subset_right) hbad))
    rw [hi',Set.ncard_coe_finset] at hs
    have hr := double_rank M hE kappa hk D C j Y ((V : Set (Fin n)) ∪ C j) (D j ∪ (recordCMask z : Set (Fin n)))
      subset_union_left (fun x hx => Or.inr (hcover x (hYU (Finset.mem_filter.mp hx).1) (Or.inr hx)))
    have hbase := Nat.cast_nonneg (α := ℝ) (natRank M (nominalPath M hE kappa D C j (activation j)))
    have hdraw : (D j).ncard = A.card := by rw [hD, Set.ncard_coe_finset]
    have hcost : (C j).ncard = G.card := by rw [hC, Set.ncard_coe_finset]
    have hun := Set.ncard_union_le (V : Set (Fin n)) (C j)
    rw [hcost,Set.ncard_coe_finset] at hun
    rw [Nat.cast_add, dd_odd, double_nom M hE kappa hk D C, show activation (2*j+1)/2 = activation j by rw [act2]; omega, hdraw] at hc
    rw [show listedMiss M hE d w i Y V = W by rw [listedMiss,if_pos hlisted,hj]]
    have hr' := Nat.cast_le (α := ℝ) |>.mpr (hr.trans hun)
    rw [Nat.cast_add] at hr'
    have hs' := Nat.cast_le (α := ℝ) |>.mpr hs
    have hc' := mul_le_mul_of_nonneg_left hr' (by norm_num [K,kappa,nu] : 0 ≤ (K : ℝ))
    linear_combination hc + hc' + hs' + 1/4 * hbase + herr + 17/8 * hcard
  · have hnil : d.D ∩ Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp (fun ⟨x,hx⟩ =>
      hne ⟨x,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,hYU (Finset.mem_inter.mp hx).2⟩⟩)
    obtain ⟨J,_,herr⟩ := exists_aug_le Q b ∅
    have hn := (chenMultiplicityExcess_nonneg _ _).trans herr
    simp only [Finset.card_empty,Nat.cast_zero,mul_zero,add_zero] at hn
    rw [hnil, Finset.card_empty,Nat.cast_zero]
    have hk' : 0 ≤ (K : ℝ) := by norm_num [K,kappa,nu]
    have hm' : 0 ≤ (mGen : ℝ) := by norm_num [mGen]
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg hk' (Nat.cast_nonneg _))
      (mul_nonneg hm' (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))) hn)
      (mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hk') (Nat.cast_nonneg _))))

end TightCorner.ChenPolicy


