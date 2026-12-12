-- Prove2me | Definitions.hex_30.hex_7a.Def_MTightCornerMixedLayer
-- name    : MTightCornerMixedLayer
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:25:46.086472+00:00
-- url     : https://prove2.me/theorems/307a50b5-5dd7-54d8-a098-c37ce3802890
-- title:
--   Matroid prophet module Submission.TightCorner.MixedLayer
-- statement:
--   Module `Submission.TightCorner.MixedLayer` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/MixedLayer.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_3b.hex_42.Def_MTightCornerMixedMiss
import Definitions.hex_42.hex_90.Def_MTightCornerLayerSwap

namespace TightCorner.Zen
open OAI.MatroidProphet Finset
attribute [local instance] Classical.propDecidable
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (M : Matroid α) (hE : M.E = Set.univ) (κ : ℕ) (D : ℕ → Set α) (G : ℕ → Finset α)
variable (h : ℕ) (p : ℝ)
variable (Zext : Set α)
variable (hG : Pairwise (fun i j => Disjoint (G i) (G j)))
variable (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

private theorem split_pair (q : α → ℝ) (U : Finset α) (f : Finset α → Finset α → ℝ) :
    bitsExpectation q univ (fun C => bitsExpectation q univ (f C)) =
    bitsExpectation q (univ \ U) (fun C => bitsExpectation q (univ \ U) (fun T =>
      bitsExpectation q U (fun V => bitsExpectation q U (fun W => f (C ∪ V) (T ∪ W))))) := by
  rw [bitsExpectation_split q univ U (subset_univ _)]
  apply bitsExpectation_congr
  intro C _
  simp_rw [bitsExpectation_split q univ U (subset_univ _)]
  rw [bitsExpectation_comm]


def beforeRank (C T : Finset α) (b : ℤ) : ℕ :=
  conditionalRank M (unobservedBirthRegion M hE κ D (mask G C) (G h) C h b ∩ (T : Set α))
    (guardedPath M hE κ D (mask G C) (h+1) (b-2) ∪ lowerCompetition M hE κ D (mask G C) (mask G T) b h ∪ Zext)

include hG hp0 hp1 in
theorem one_layer (i : ℕ) (hi : i ∈ range (pathHorizon h-1)) :
    let q := fun _ : α => p
    p * bitsExpectation q univ (fun C => bitsExpectation q univ (fun T =>
      ∑ e ∈ G h, bitsExpectation q (G h) (fun V => win M hE κ D G e h (Zext ∪ (V : Set α)) i C T))) ≤
    bitsExpectation q univ (fun C => bitsExpectation q univ (fun T =>
      (beforeRank M hE κ D G h Zext C T (-(i:ℤ)) : ℝ))) := by
  intro q
  let b := -(i:ℤ)
  have hb : activation h+2 ≤ b := by
    have := mem_range.mp hi; unfold pathHorizon at this; unfold activation b; omega
  rw [split_pair q (G h),split_pair q (G h),← bitsExpectation_mul_left]
  apply bitsExpectation_mono q (fun _ => hp0) (fun _ => hp1)
  intro C hC
  rw [← bitsExpectation_mul_left]
  apply bitsExpectation_mono q (fun _ => hp0) (fun _ => hp1)
  intro T hT
  let X := nominalPath M hE κ D (mask G C) h
  let B := (G h).filter (fun e => e ∈ X b ∧ e ∉ X (b-1))
  let K := lowerCompetition M hE κ D (mask G C) (mask G T) b h
  let P := X (b-2) ∪ K ∪ Zext
  let A := fun V W => guardedPath M hE κ D (mask G (C ∪ V)) (h+1) (b-2) ∪
    lowerCompetition M hE κ D (mask G (C ∪ V)) (mask G (T ∪ W)) b h ∪ Zext
  let S := fun V W => unobservedBirthRegion M hE κ D (mask G (C ∪ V)) (G h) (C ∪ V : Finset α) h b ∩
    ((T ∪ W : Finset α) : Set α)
  have ha (V : Finset α) (hV : V ⊆ G h) (W : Finset α) (hW : W ⊆ G h) :
      A V W ⊆ M.closure (P ∪ ((V \ B : Finset α) : Set α)) := by
    unfold A
    rw [lower_before M hE κ D G h hG C V T W hV hW,guardedPath_succ,
      mask_at G h C V hC hV,nom_before M hE κ D G h hG C V hV,show b-2+1 = b-1 by omega]
    refine Set.union_subset (Set.union_subset ?_ ?_) ?_
    · apply M.closure_mono
      rintro e (he|⟨hv,hx⟩)
      · exact Or.inl (Or.inl (Or.inl he))
      · exact Or.inr (mem_sdiff.mpr ⟨hv,fun he => (mem_filter.mp he).2.2 hx⟩)
    · exact fun _ he => M.mem_closure_of_mem (Or.inl (Or.inl (Or.inr he))) (by simp [hE])
    · exact fun _ he => M.mem_closure_of_mem (Or.inl (Or.inr he)) (by simp [hE])
  have hs (V : Finset α) (hV : V ⊆ G h) (W : Finset α) (_ : W ⊆ G h) :
      S V W = (((B \ V) ∩ W : Finset α) : Set α) := by
    unfold S unobservedBirthRegion
    rw [if_pos hb,nom_before M hE κ D G h hG C V hV]
    ext e
    by_cases he : e ∈ G h
    · have hc : e ∉ C := fun hm => (mem_sdiff.mp (hC hm)).2 he
      have ht : e ∉ T := fun hm => (mem_sdiff.mp (hT hm)).2 he
      simp [B,X,he,hc,ht]
    · simp [B,he]
  refine le_trans ?_ (layer_swap M hE q (fun _ => hp0) (fun _ => hp1) (G h) (G h) B
    (filter_subset _ _) (Subset.refl _) P A S ha hs)
  let F := fun e => bitsExpectation q (G h) (fun V => if e ∈ B ∧ e ∉ M.closure (P ∪ (V : Set α)) then (1:ℝ) else 0)
  change _ ≤ ∑ e ∈ G h, p * F e
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hp0
  refine le_of_eq ?_
  refine Eq.trans ?_ (bitsExpectation_const q (G h) _)
  apply bitsExpectation_congr
  intro V hV
  refine Eq.trans ?_ (bitsExpectation_const q (G h) _)
  apply bitsExpectation_congr
  intro W hW
  apply sum_congr rfl
  intro e he
  unfold F
  apply bitsExpectation_congr
  intro Z _
  unfold win
  dsimp only
  rw [nom_before M hE κ D G h hG C V hV,lower_before M hE κ D G h hG C V T W hV hW]
  simp only [B,mem_filter,he,true_and,and_assoc,P,Set.union_assoc]
  rfl

end
end TightCorner.Zen


