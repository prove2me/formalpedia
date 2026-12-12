-- Prove2me | Definitions.hex_be.hex_95.Def_MTightCornerDoubleRank
-- name    : MTightCornerDoubleRank
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:05:19.605022+00:00
-- url     : https://prove2.me/theorems/be95493c-a5f6-5e79-a441-62f736a92db6
-- title:
--   Matroid prophet module Submission.TightCorner.DoubleRank
-- statement:
--   Module `Submission.TightCorner.DoubleRank` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/DoubleRank.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_1e.hex_f5.Def_MTightCornerDoubleClock
import Definitions.hex_87.hex_a0.Def_MOAIProbabilityMatroidProphetPathStatistics
import Mathlib.Data.Set.Card.Arithmetic

namespace TightCorner.Zen
open OAI.MatroidProphet OAI.MatroidProphet.Pivots Set
attribute [local instance] Classical.propDecidable
noncomputable section
variable {α : Type*} [Fintype α]
variable (M : Matroid α) (hE : M.E = univ) (κ : ℕ) (hκ : 0 < κ) (D C : ℕ → Set α) (h : ℕ)

def freeAt (X : ℤ → Set α) (V : Set α) (b : ℤ) (e : α) :=
  e ∈ X b ∧ e ∉ M.closure (X (b-1) ∪ V)

def misses (Y : Finset α) (V : Set α) : Finset α :=
  Y.filter (fun e => e ∉ D h ∧ ∃ b, activation h + 2 ≤ b ∧ b ≤ 0 ∧
    freeAt M (nominalPath M hE κ D C h) V b e)

include hκ in
theorem double_count (Y : Finset α) (hnl : ∀ e ∈ Y, e ∉ M.closure ∅)
    (hfree : ∀ e ∈ Y, e ∉ nominalPath M hE κ D C h (activation h)) :
    ((Y : Set α) ∩ D h).ncard ≤
      safeLayerStatistic M hE κ (dd D) (cc C) (fun _ => ∅) (2*h+1) (Y : Set α) (D h) 0 := by
  classical
  let X := nominalPath M hE κ D C h
  let a := activation (2*h+1)
  let L := safeLayerSet M hE κ (dd D) (cc C) (fun _ => ∅) (2*h+1) (Y : Set α) (D h) 0
  have hs : (Y : Set α) ∩ D h ⊆ ⋃ b : ParityWindow a 0, L b := by
    intro e he
    have he0 := hfree e he.1
    have hn := hnl e he.1
    let b := nominalBirth M hE κ D C h e
    have hb := nominalBirth_bounds M hE κ D C h e
    have hblo : activation h < b := lt_of_not_ge (fun hh => he0 ((mem_nominal_iff_birth_le M hE κ D C h e hn _).mpr hh))
    have hbhi : b ≤ 0 := hb.2
    have ha : a = 2 * activation h := act2 h
    let z : ParityWindow a 0 := ⟨⟨2*b, by rw [mem_Icc]; omega⟩, by change 2*b%2 = (0:ℤ);omega⟩
    refine mem_iUnion.mpr ⟨z, ?_⟩
    have hm := (nominalBirth_eq_iff_departure M hE κ D C h e hn b).mp rfl
    simp only [L, safeLayerSet, nominalLayerSet, mem_sdiff, mem_inter_iff, mem_ofPred_eq,
      no_comp, union_empty, dd_odd, double_nom M hE κ hκ D C, double_guard M hE κ hκ D C, z,
      act2, show 2*b/2 = b by omega, show (2*b-1)/2 = b-1 by omega, show (2*b-2)/2 = b-1 by omega]
    refine ⟨⟨he.2,he.1,by omega,by omega,hm.1,hm.2⟩,?_⟩
    have hn' := hm.2
    rw [nominalPath,densityEnabled,if_pos (show activation h ≤ b-1 by omega)] at hn'
    exact hn'
  have hc : (⋃ i, L i).ncard ≤ ∑ i, (L i).ncard := by
    exact Set.ncard_iUnion_le_of_fintype L
  exact (ncard_mono hs).trans hc

include hκ in
theorem double_rank (Y : Finset α) (V O : Set α)
    (hO : D h ⊆ O) (hm : (misses M hE κ D C h Y V : Set α) ⊆ O) :
    nominalRankStatistic M hE κ (dd D) (cc C) (fun _ => ∅) (2*h+1) (Y : Set α) O 0 ≤ V.ncard := by
  let a := activation (2*h+1)
  let X := nominalPath M hE κ (dd D) (cc C) (2*h+1)
  let L := parityPoints a 0
  let S := unobservedBirthRegion M hE κ (dd D) (cc C) (Y : Set α) O (2*h+1)
  have hX : Monotone X := nominalPath_mono M hE κ _ _ _
  have hh := rankCost_spaced M V L (a-4) 1 (by dsimp [a,activation];omega)
    (fun b hb => by have := (mem_parityPoints _ _ _).mp hb; omega)
    (fun b hb => ((mem_parityPoints _ _ _).mp hb).2.1)
    (by
      intro b hb c hc hbc
      have := ((mem_parityPoints _ _ _).mp hb).2.2
      have := ((mem_parityPoints _ _ _).mp hc).2.2
      omega) X (fun b => X (b-2)) (fun b => M.closure (X (b-2) ∪ V)) S hX
      (fun _ _ => Subset.rfl) (fun _ _ => subset_union_left.trans (M.subset_closure _ (by simp [hE])))
      (fun _ _ => Subset.rfl) (fun b _ => Set.union_subset (hX (by omega))
        (unobservedBirthRegion_subset M hE κ _ _ _ _ _ b))
  have hz : (∑ b ∈ L, conditionalRank M (S b) (M.closure (X (b-2) ∪ V))) = 0 := by
    apply Finset.sum_eq_zero
    intro b hb
    have hs : S b ⊆ M.closure (X (b-2) ∪ V) := by
      intro e he
      have hmem := (mem_parityPoints _ _ _).mp hb
      have heven : b%2 = 0 := hmem.2.2
      have hhi := hmem.2.1
      unfold S unobservedBirthRegion at he
      split at he
      next hlo =>
        obtain ⟨⟨heY,heX,_⟩,heO⟩ := he
        rw [act2] at hlo
        unfold X
        rw [double_nom M hE κ hκ D C,show (b-2)/2=b/2-1 by omega]
        rw [double_nom M hE κ hκ D C] at heX
        by_contra hn
        have hgap : b/2 ≠ activation h + 1 := by
          intro heq
          rw [heq, nominalPath_baseline_gap] at heX
          rw [heq, show activation h+1-1 = activation h by omega] at hn
          exact hn (M.mem_closure_of_mem (Or.inl heX) (by simp [hE]))
        exact heO (hm (Finset.mem_filter.mpr ⟨heY,fun hd => heO (hO hd),b/2,by omega,by omega,heX,hn⟩))
      next => exact False.elim he
    rw [conditionalRank, union_eq_self_of_subset_left hs, Nat.sub_self]
  rw [hz, zero_add] at hh
  unfold L at hh
  rw [sum_parityPoints] at hh
  have hs (b : ParityWindow a 0) : S b.val.val =
      nominalLayerSet M hE κ (dd D) (cc C) (2*h+1) (Y : Set α) 0 b \ O :=
    unobservedBirthRegion_eq_nominalLayer M hE κ _ _ _ _ _ 0 b
  simp_rw [hs] at hh
  simpa only [nominalRankStatistic,no_comp,union_empty] using hh.trans (natRank_le_ncard M V)

end
end TightCorner.Zen


