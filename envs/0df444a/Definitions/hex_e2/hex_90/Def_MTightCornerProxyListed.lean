-- Prove2me | Definitions.hex_e2.hex_90.Def_MTightCornerProxyListed
-- name    : MTightCornerProxyListed
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:29:31.573081+00:00
-- url     : https://prove2.me/theorems/e290251a-8669-560a-b50f-9f72fe3f4359
-- title:
--   Matroid prophet module Submission.TightCorner.ProxyListed
-- statement:
--   Module `Submission.TightCorner.ProxyListed` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ProxyListed.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_0a.hex_1f.Def_MTightCornerProxyPath
import Definitions.hex_be.hex_f7.Def_MTightCornerProxySelect
import Definitions.hex_89.hex_31.Def_MTightCornerChenListedResource
import Definitions.hex_01.hex_5f.Def_MTightCornerChenCost
import Definitions.hex_3a.hex_de.Def_MTightCornerPostOwn
import Definitions.hex_df.hex_57.Def_MTightCornerMixedTransfer

namespace TightCorner.ChenPolicy
open OAI.MatroidProphet OAI.MatroidProphet.MainAlgorithm Finset TightCorner.Zen
noncomputable section
variable {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ) (d : MainMasks n)
  (w : Fin n → Option ℤ) (i : ℤ)
set_option maxHeartbeats 1600000

def liveGroups (j : ℕ) := pathGroups M d w j \ d.D

theorem live_mask (C : Finset (Fin n)) :
    mask (liveGroups M d w) C = groupMask M d w (C \ d.D) := by
  funext j
  rw [groupMask_eq_inter]
  ext e
  simp only [mask,liveGroups,Set.mem_inter_iff,mem_coe,mem_sdiff]
  tauto

private theorem proxy_congr {j : ℕ} (hj : (groups M d w)[j]? = some i)
    (C R T : Finset (Fin n)) (a : Bool) (V : Set (Fin n)) :
    let G := liveGroups M d w
    let D := groupMask M d w d.D
    let U := blend (higherTrueGroups M d w i) C R
    proxyRank M hE kappa D (mask G C) (mask G T) j (G j) C T (boolParity a) V =
      proxyRank M hE kappa D (mask G U) (mask G T) j (G j) U T (boolParity a) V := by
  intro G D U
  have he {l : ℕ} (hl : l ≤ j) (e : Fin n) (he : e ∈ G l) : e ∈ C ↔ e ∈ U := by
    have hg : e ∈ (pathGroups M d w l : Set (Fin n)) := (mem_sdiff.mp he).1
    rw [pathGroups_coe] at hg
    have hw : w e = (groups M d w)[l]? := hg.2.2
    have hn : e ∉ higherTrueGroups M d w i := by
      intro hh
      obtain ⟨v,hv,hi⟩ := (mem_filter.mp hh).2
      rcases hl.eq_or_lt with rfl | hlt
      · rw [hj,hv] at hw; simp at hw; omega
      · obtain ⟨k,hk,hi'⟩ := groups_earlier_key M d w hj hlt
        rw [hk,hv] at hw; simp at hw; omega
    simp [U,blend,hn]
  have hm (l : ℕ) (hl : l ≤ j) : mask G C l = mask G U l := by
    ext e; simp only [mask,Set.mem_inter_iff,mem_coe]; exact and_congr_left (he hl e)
  have hn := fun k => nominalPath_congr_prefix M hE kappa D (mask G C) D (mask G U) j
    (fun _ _ => rfl) (fun l hl => hm l hl.le) k
  have hk := fun k => lowerCompetition_congr_prefix M hE kappa D (mask G C) (mask G T) D
    (mask G U) (mask G T) j (fun _ _ => rfl) (fun l hl => hm l hl.le) (fun _ _ => rfl) k
  unfold proxyRank
  apply sum_congr rfl
  intro b _
  rw [guardedPath_succ,guardedPath_succ,hk,hn,hn,hm j le_rfl]
  congr 1
  ext e
  simp only [nominalLayerSet,Set.mem_inter_iff,Set.mem_sdiff,Set.mem_ofPred_eq,mem_coe,hn]
  by_cases hg : e ∈ G j
  · rw [he le_rfl e hg]
  · simp [hg]

/-- At fixed density mask and fixed replacement R for the higher guards,
select a common V before drawing the lower and focal guards C. -/
theorem listed_proxy {j : ℕ} (hj : (groups M d w)[j]? = some i) (R : Finset (Fin n)) :
    let G := liveGroups M d w
    let D := groupMask M d w d.D
    let high := higherTrueGroups M d w i
    let I := d.D ∩ high
    let W := (R \ d.D) ∩ high
    ∃ V : Finset (Fin n), ∃ cost : Finset (Fin n) → ℝ,
      (V.card : ℝ) ≤ W.card + 4 * (I.card : ℝ) / kappa ∧
      bitsExpectation (fun _ => (tau : ℝ)) univ cost ≤ (I.card : ℝ) / kappa / 20 ∧
      ∀ (C T : Finset (Fin n)) (a : Bool),
        let U := blend high C R
        (proxyRank M hE kappa D (mask G C) (mask G T) j (G j) C T (boolParity a) V : ℝ) ≤
          (trueLambda M hE ⟨d.H,d.D,U \ d.D,T \ d.D,a⟩ w i : ℝ) + cost C := by
  intro G D high I W
  let l := (groups M d w).length - (j+1)
  have hlen : j+1+l = (groups M d w).length := by
    have := (List.getElem?_eq_some_iff.mp hj).1; unfold l; omega
  have hd (r : ℕ) (hr : r < l) : D (j+1+r) ⊆ I :=
    groupMask_later_subset M d w d.D hj (by omega) (by omega)
  have hsum : (∑ r ∈ range l, (D (j+1+r)).ncard) ≤ I.card :=
    sum_groupMask_card_le M d w (range l) (fun r => j+1+r)
      (by intro a _ b _ h; change j+1+a = j+1+b at h; omega) d.D I (fun r hr => hd r (mem_range.mp hr))
  choose f hf hg using (fun C : Finset (Fin n) => Proxy.chain M hE kappa (by norm_num [kappa]) D
    (mask G (blend high C R)) I (j+1) l hd)
  have hf' (C) : Proxy.Price kappa I I.card (f C) := ⟨fun V => ((hf C).size V).trans hsum,(hf C).drop⟩
  obtain ⟨V,hc,hv,hmean⟩ := Proxy.select kappa (by norm_num [kappa]) I W (fun _ => (tau : ℝ))
    (fun _ => by norm_num [tau]) (fun _ => by norm_num [tau]) f hf'
  refine ⟨V,fun C => (f C V : ℝ),hc,hmean,?_⟩
  intro C T a U
  have hw (r : ℕ) (hr : r < l) : mask G U (j+1+r) ⊆ V := by
    rw [show mask G U = _ from live_mask M d w U]
    apply Set.Subset.trans (groupMask_later_subset M d w (U \ d.D) hj (by omega : j+1+r < (groups M d w).length) (by omega))
    intro e he
    obtain ⟨he,hhi⟩ := mem_inter.mp he
    obtain ⟨he,hne⟩ := mem_sdiff.mp he
    have her : e ∈ R := (mem_inter.mp ((mem_union.mp he).resolve_left (fun hh => (mem_sdiff.mp hh).2 hhi))).1
    exact hv (mem_inter.mpr ⟨mem_sdiff.mpr ⟨her,hne⟩,hhi⟩)
  obtain ⟨J,hJ,hgen⟩ := hg C V hw
  have hr := later_proxy M hE kappa D (mask G U) (mask G T) j l (G j) U T (boolParity a) V J hgen
  let m : MainMasks n := ⟨d.H,d.D,U \ d.D,T \ d.D,a⟩
  have hi : i ∈ groups M m w := List.mem_of_getElem? hj
  have heq : (groups M m w).idxOf i = j := by
    have hh := groups_get?_idxOf M m w i hi
    exact le_antisymm (by by_contra! h; have := groups_earlier_key M m w hh h; obtain ⟨k,hk,hlt⟩ := this; rw [show (groups M m w)[j]? = some i from hj] at hk; simp at hk; omega)
      (by by_contra! h; obtain ⟨k,hk,hlt⟩ := groups_earlier_key M m w (show (groups M m w)[j]? = some i from hj) h; rw [hh] at hk; simp at hk; omega)
  rw [proxy_congr M hE d w i hj C R T a V]
  change (proxyRank M hE kappa D (mask G U) (mask G T) j (G j) U T (boolParity a) V : ℝ) ≤ (trueLambda M hE m w i : ℝ) + _
  rw [trueLambda,if_pos hi,heq]
  rw [hlen] at hr
  unfold D at hr ⊢
  rw [show mask G U = _ from live_mask M d w U,show mask G T = _ from live_mask M d w T] at hr ⊢
  have he : finalRankStatistic M hE kappa (groupMask M d w d.D) (groupMask M d w (U \ d.D))
      (groupMask M d w (T \ d.D)) j (groups M d w).length (G j) U T (boolParity a) =
      listedLambda M hE m w j := by
    unfold listedLambda finalRankStatistic
    apply sum_congr rfl
    intro b _
    congr 1
    ext e
    have hg : (G j : Set (Fin n)) = groupMask M d w univ j \ (d.D : Set (Fin n)) := by
      rw [show G j = pathGroups M d w j \ d.D from rfl,coe_sdiff,pathGroups_coe]
    have hm : groupMask M m w univ j = groupMask M d w univ j := rfl
    have ho : m.H = d.H := rfl
    have hn : e ∈ groupMask M d w univ j → e ∉ d.H := fun he => he.2.1.2.1
    simp only [nominalLayerSet,Set.mem_inter_iff,Set.mem_sdiff,Set.mem_ofPred_eq,hg,hm,ho,
      show m.D = d.D from rfl,show m.C = U \ d.D from rfl,show m.T = T \ d.D from rfl,
      mem_coe,mem_sdiff,mem_union,show groupMask M m w = groupMask M d w from rfl]
    tauto
  rw [he] at hr
  dsimp only
  exact_mod_cast hr.trans (Nat.add_le_add_left hJ _)

end
end TightCorner.ChenPolicy


