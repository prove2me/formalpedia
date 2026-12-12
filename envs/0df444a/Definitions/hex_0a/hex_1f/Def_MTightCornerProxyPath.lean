-- Prove2me | Definitions.hex_0a.hex_1f.Def_MTightCornerProxyPath
-- name    : MTightCornerProxyPath
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:20:38.502438+00:00
-- url     : https://prove2.me/theorems/0a1fc832-5ae8-5c95-be4b-7d403d95aa60
-- title:
--   Matroid prophet module Submission.TightCorner.ProxyPath
-- statement:
--   Module `Submission.TightCorner.ProxyPath` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ProxyPath.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_74.hex_33.Def_MTightCornerProxyStep

namespace TightCorner.Proxy
open OAI.MatroidProphet Set Finset
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (M : Matroid α) (hE : M.E = Set.univ) (κ : ℕ) (hκ : 0 < κ)
variable (D C : ℕ → Set α) (I : Finset α)

include hκ in
theorem single (j : ℕ) (hd : D j ⊆ I) :
    ∃ f : Finset α → ℕ, Price κ I (D j).ncard f ∧ ∀ V, ∃ J : Set α, J.ncard ≤ f V ∧
      ∀ k, nominalPath M hE κ D C j k ⊆ M.closure ((guardedPath M hE κ D C j k ∪ (V : Set α)) ∪ J) := by
  let P := guardedPath M hE κ D C j
  let X := nominalPath M hE κ D C j
  let a := activation j
  have aux (n : ℕ) : ∃ f : Finset α → ℕ, Price κ I (D j ∩ X (a-1+n)).ncard f ∧
      ∀ V, ∃ J : Set α, J.ncard ≤ f V ∧ ∀ k ≤ a-1+n, X k ⊆ M.closure ((P k ∪ (V : Set α)) ∪ J) := by
    induction n with
    | zero =>
      refine ⟨_,Price.zero _ _ _,fun V => ⟨∅,by simp,?_⟩⟩
      intro k hk
      rw [show X k = M.closure ∅ from nominalPath_early M hE κ D C j (by unfold a at hk; omega)]
      exact M.closure_mono (Set.empty_subset _)
    | succ n ih =>
      let b := a-1+n
      rw [Nat.cast_succ, ← add_assoc]
      have he : X (b+1) = densityExpansion M hE κ (D j) (P (b+1)) := by
        unfold X nominalPath densityEnabled
        rw [if_pos (show activation j ≤ b+1 by unfold b a; omega)]
      have hs : X b ⊆ X (b+1) := nominalPath_mono M hE κ D C j (by omega)
      have step := density_step M hE κ hκ (D j) (P (b+1)) (X b) hd (hs.trans_eq he)
      dsimp only at step
      rw [← he] at step
      obtain ⟨f,hf,hF⟩ := ih
      obtain ⟨g,hg,hG⟩ := step
      have hl := Set.ncard_mono (Set.inter_subset_inter_right (D j) hs)
      refine ⟨_,hf.add hg (by change (D j ∩ X b).ncard + _ ≤ (D j ∩ X (b+1)).ncard; omega),?_⟩
      intro V
      obtain ⟨F,hfc,hfs⟩ := hF V
      obtain ⟨G,hgc,hgs⟩ := hG V
      refine ⟨F ∪ G,(Set.ncard_union_le F G).trans (add_le_add hfc hgc),?_⟩
      intro k hk
      by_cases hb : k ≤ b
      · exact (hfs k hb).trans (M.closure_mono (Set.union_subset_union Set.Subset.rfl Set.subset_union_left))
      have hkb : k = b+1 := by change k ≤ b+1 at hk; omega
      subst k
      apply hgs.trans
      apply M.closure_subset_closure_of_subset_closure
      have hm : P b ⊆ P (b+1) := guardedPath_mono M hE κ D C j (by omega)
      refine Set.union_subset (Set.union_subset (Set.union_subset ?_ ?_) ?_) ?_
      · exact fun e he => M.mem_closure_of_mem (Or.inl (Or.inl he)) (by simp [hE])
      · exact (hfs b le_rfl).trans (M.closure_mono (Set.union_subset_union
          (Set.union_subset_union hm Set.Subset.rfl) Set.subset_union_left))
      · exact fun e he => M.mem_closure_of_mem (Or.inl (Or.inr he)) (by simp [hE])
      · exact fun e he => M.mem_closure_of_mem (Or.inr (Or.inr he)) (by simp [hE])
  obtain ⟨f,hf,hF⟩ := aux (pathHorizon j+1)
  have ht : a-1+((pathHorizon j+1 : ℕ) : ℤ) = 0 := by
    have := activation_add_horizon j; unfold a; omega
  rw [ht,show X 0 = Set.univ from nominalPath_nonnegative M hE κ D C j le_rfl,Set.inter_univ] at hf
  rw [ht] at hF
  refine ⟨f,hf,?_⟩
  intro V
  obtain ⟨J,hc,hs⟩ := hF V
  refine ⟨J,hc,fun k => ?_⟩
  rcases le_total k 0 with hk|hk
  · exact hs k hk
  rw [guardedPath_nonnegative M hE κ D C j hk,Set.univ_union,Set.univ_union]
  exact (Set.subset_univ _).trans (M.subset_closure _ (by simp [hE]))

/- A common proxy works for *all* times. Only the guards must already lie in V. -/
include hκ in
theorem chain (j t : ℕ) (hd : ∀ i < t, D (j+i) ⊆ I) :
    ∃ f : Finset α → ℕ, Price κ I (∑ i ∈ range t, (D (j+i)).ncard) f ∧
      ∀ V : Finset α, (∀ i < t, C (j+i) ⊆ V) → ∃ J : Set α, J.ncard ≤ f V ∧
        ∀ k, guardedPath M hE κ D C (j+t) k ⊆ M.closure ((guardedPath M hE κ D C j k ∪ (V : Set α)) ∪ J) := by
  induction t with
  | zero =>
    refine ⟨_,Price.zero _ _ _,fun V _ => ⟨∅,by simp,fun k e he => ?_⟩⟩
    exact M.mem_closure_of_mem (Or.inl (Or.inl he)) (by simp [hE])
  | succ t ih =>
    obtain ⟨f,hf,hF⟩ := ih (fun i hi => hd i (by omega))
    obtain ⟨g,hg,hG⟩ := single M hE κ hκ D C I (j+t) (hd t (by omega))
    rw [Finset.sum_range_succ]
    refine ⟨_,hf.add hg le_rfl,?_⟩
    intro V hv
    obtain ⟨F,hfc,hfs⟩ := hF V (fun i hi => hv i (by omega))
    obtain ⟨G,hgc,hgs⟩ := hG V
    refine ⟨F ∪ G,(Set.ncard_union_le F G).trans (add_le_add hfc hgc),?_⟩
    intro k
    rw [show j+t.succ = (j+t)+1 by omega,guardedPath_succ]
    apply M.closure_subset_closure_of_subset_closure
    apply Set.union_subset
    · apply (hgs k).trans
      apply M.closure_subset_closure_of_subset_closure
      refine Set.union_subset (Set.union_subset ?_ ?_) ?_
      · exact (hfs k).trans (M.closure_mono (Set.union_subset_union Set.Subset.rfl Set.subset_union_left))
      · exact fun e he => M.mem_closure_of_mem (Or.inl (Or.inr he)) (by simp [hE])
      · exact fun e he => M.mem_closure_of_mem (Or.inr (Or.inr he)) (by simp [hE])
    · exact fun e he => M.mem_closure_of_mem (Or.inl (Or.inr (hv t (by omega) he.1))) (by simp [hE])

end TightCorner.Proxy


