-- Prove2me | Definitions.hex_6a.hex_c2.Def_MTightCornerMixedPath
-- name    : MTightCornerMixedPath
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:23:35.239792+00:00
-- url     : https://prove2.me/theorems/6ac2721f-9dbc-516c-b3c4-442b4ead0001
-- title:
--   Matroid prophet module Submission.TightCorner.MixedPath
-- statement:
--   Module `Submission.TightCorner.MixedPath` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/MixedPath.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_0b.hex_fc.Def_MTightCornerMixedHazard

namespace TightCorner.Zen
open OAI.MatroidProphet Finset
attribute [local instance] Classical.propDecidable
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (M : Matroid α) (hE : M.E = Set.univ) (κ : ℕ) (D : ℕ → Set α) (G : ℕ → Finset α)
variable (q : α → ℝ) (d : α) (h : ℕ) (V : Set α)
variable (hG : Pairwise (fun i j => Disjoint (G i) (G j)))
variable (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∀ e, q e ≤ 1)

abbrev mask (C : Finset α) (i : ℕ) := (C : Set α) ∩ (G i : Set α)

def pair (k : ℤ) (S : ℕ → Set α) (C T : Finset α) : ℝ :=
  if d ∈ S h then
    (if d ∉ reverseNominal M hE κ D (mask G C) S k h then 1 else 0) *
    (if d ∈ M.closure (reverseNominal M hE κ D (transitionHybrid M hE κ k D S G C T) S k h ∪ V)
      then 0 else 1) else 0

include hG in
private theorem pair_mean (k : ℤ) (S : ℕ → Set α) :
    bitsExpectation q univ (fun C => bitsExpectation q univ (pair M hE κ D G d h V k S C)) =
      pot M hE κ D G q d h V k S := by
  let φ : Set α → ℝ := fun A => if d ∉ densityEnabled M hE κ (D h) (activation h) k A then 1 else 0
  let ψ : Finset α → ℝ := fun C => if d ∈ M.closure (reverseNominal M hE κ D (mask G C) S k h ∪ V) then 0 else 1
  have hi := source_reverse_hybrid_independent M hE κ k D S G h hG univ (fun _ _ => subset_univ _) q φ ψ
  unfold pot
  by_cases hd : d ∈ S h
  · rw [if_pos hd, reverseHazard_eq]
    have he : sHaz M hE κ D G q d h V k S = bitsExpectation q univ ψ := by
      simp only [sHaz, bitsFailure, covered, empty_union, ψ, mask]
    rw [he]
    refine Eq.trans ?_ hi
    apply bitsExpectation_congr
    intro C hC
    apply bitsExpectation_congr
    intro T hT
    simp only [pair, hd, ite_true, ψ]
    rw [← sourceReverseTree_hybrid_output M hE κ k D S G h hG univ (fun _ _ => subset_univ _) C T hC hT]
    rfl
  · change bitsExpectation q univ (fun C => bitsExpectation q univ (fun T => pair M hE κ D G d h V k S C T)) = _
    simp only [pair, hd, ite_false, bitsExpectation_const]

abbrev state (m : ℕ) (C : Finset α) := reverseFinal M hE κ D G h m (-1) (fun _ => Set.univ) C

include hG in
private theorem pair_tower (m : ℕ) (k : ℤ) :
    bitsExpectation q univ (fun C => pot M hE κ D G q d h V k (state M hE κ D G h m C)) =
    bitsExpectation q univ (fun C => bitsExpectation q univ
      (pair M hE κ D G d h V k (state M hE κ D G h m C) C)) := by
  let f := fun R C => bitsExpectation q univ (pair M hE κ D G d h V k R C)
  have ht := reversePrefixTree_tower M hE κ D G h hG m (-1) _ (reverseClosed_univ M hE κ D (-1)) q f (by
    intro R C C' hC
    apply bitsExpectation_congr
    intro T _
    unfold pair mask
    rw [reverseNominal_mask_congr M hE κ D R G k h C C' hC,
        reverseHybrid_mask_congr M hE κ D R G k h C C' T hC])
  simp only [reversePrefixTree_run M hE κ D G h hG m (-1) _ (reverseClosed_univ M hE κ D (-1))] at ht
  refine Eq.trans ?_ ht.symm
  apply bitsExpectation_congr
  intro C _
  exact (pair_mean M hE κ D G q d h V hG k _).symm

include hG in
theorem state_eq (m : ℕ) (C : Finset α) {j : ℕ} (hj : j ≤ h) :
    state M hE κ D G h m C j = nominalPath M hE κ D (mask G C) j (-(m:ℤ)) := by
  unfold state
  rw [← reversePrefixTree_run M hE κ D G h hG m (-1) _ (reverseClosed_univ M hE κ D (-1))]
  exact reversePrefixTree_from_univ_path M hE κ D G h hG m C hj

/-- A marginally unspanned label after lower competition but before later groups. -/
def win (m : ℕ) (C T : Finset α) : ℝ :=
  let b := -(m:ℤ)
  let X := nominalPath M hE κ D (mask G C) h
  let K := lowerCompetition M hE κ D (mask G C) (mask G T) b h
  if d ∈ X b ∧ d ∉ X (b-1) ∧ d ∉ M.closure ((X (b-2) ∪ K) ∪ V) then 1 else 0

include hG in
private theorem pair_le_win (m : ℕ) (hm : activation h + 2 ≤ -(m:ℤ)) (C T : Finset α) :
    pair M hE κ D G d h V (-(m:ℤ)-1) (state M hE κ D G h m C) C T ≤ win M hE κ D G d h V m C T := by
  let b := -(m:ℤ)
  let S := state M hE κ D G h m C
  have hs : ∀ j ≤ h, S j = nominalPath M hE κ D (mask G C) j b :=
    fun _ hj => state_eq M hE κ D G h hG m C hj
  have hsub := hybrid_actual_containment M hE κ D S G C T b h hs (by dsimp [b]; omega)
  have hbase : nominalPath M hE κ D (mask G C) h (b-2) ∪
      lowerCompetition M hE κ D (mask G C) (mask G T) b h ⊆
      reverseNominal M hE κ D (transitionHybrid M hE κ (b-1) D S G C T) S (b-1) h := by
    refine Set.Subset.trans (Set.union_subset ?_ ?_) hsub
    · unfold nominalPath densityEnabled
      rw [if_pos (show activation h ≤ b-2 by dsimp [b]; omega)]
      exact densityExpansion_mono M hE κ _ Set.subset_union_left
    · exact Set.Subset.trans Set.subset_union_right (densityExpansion_extensive M hE κ _ _)
  unfold pair win
  dsimp only
  rw [show state M hE κ D G h m C h = _ from hs h le_rfl,
    reverseNominal_actual_state M hE κ D S G C b h hs]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> try norm_num
  all_goals
    have hn : d ∉ M.closure ((nominalPath M hE κ D (mask G C) h (b-2) ∪
        lowerCompetition M hE κ D (mask G C) (mask G T) b h) ∪ V) :=
      fun he => (by assumption : d ∉ M.closure (reverseNominal M hE κ D (transitionHybrid M hE κ (b-1) D S G C T) S (b-1) h ∪ V))
        (M.closure_mono (Set.union_subset_union hbase Set.Subset.rfl) he)
    tauto

private theorem cost_sum (P : ℤ → (ℕ → Set α) → ℝ) (m : ℕ) (k : ℤ) (S : ℕ → Set α) (C : Finset α) :
    reverseCost M hE κ D G h (fun l R R' => P l R + P (l-1) R') m k S C =
    2 * reverseCost M hE κ D G h (fun l R _ => P l R) m k S C +
      P (k-m) (reverseFinal M hE κ D G h m k S C) - P k S := by
  induction m generalizing k S with
  | zero => simp [reverseCost, reverseFinal]
  | succ m ih =>
    rw [reverseCost, reverseCost, reverseFinal, ih]
    rw [show k - 1 - (m:ℤ) = k - ((m+1 : ℕ) : ℤ) by omega]
    ring

include hG hq0 hq1 in
theorem path_mixed (m : ℕ) (hm : activation h + 1 ≤ -(m:ℤ)) :
    bitsExpectation q univ (fun C => ∑ i ∈ range m, hole M d V
      (nominalPath M hE κ D (mask G C) h (-(i:ℤ))) (nominalPath M hE κ D (mask G C) h (-(i:ℤ)-1))) ≤
    2 * bitsExpectation q univ (fun C => bitsExpectation q univ (fun T =>
      ∑ i ∈ range m, win M hE κ D G d h V i C T)) +
    bitsExpectation q univ (fun C => if d ∈ nominalPath M hE κ D (mask G C) h (-(m:ℤ)) then 1 else 0) := by
  let P := pot M hE κ D G q d h V
  let f := fun (_ : ℤ) (S S' : ℕ → Set α) => hole M d V (S h) (S' h)
  let g := fun k S S' => P k S + P (k-1) S'
  let init := fun _ : ℕ => (Set.univ : Set α)
  have hb := reverseMeanCost_le_of_step M hE κ D G h hG q hq0 hq1 f g (by
    intro k S hc
    dsimp only [g]
    rw [bitsExpectation_add, bitsExpectation_const]
    exact mixed_step M hE κ D G q d h V hG hq0 hq1 k S hc) m (-1) init (reverseClosed_univ M hE κ D (-1))
  refine le_trans (le_of_eq ?_) (hb.trans ?_)
  · apply bitsExpectation_congr
    intro C _
    rw [reverseCost_eq_sum]
    apply sum_congr rfl
    intro i _
    let R := state M hE κ D G h i C
    have hs := fun j (hj : j ≤ h) => state_eq M hE κ D G h hG i C hj
    have hx := reverseStepTree_run_coordinate M hE κ (-(i:ℤ)-1) D R G h hG C (le_refl h)
    rw [reverseNominal_actual_state M hE κ D R G C (-(i:ℤ)) h hs] at hx
    simp only [f, show (-1:ℤ) - i = -(i:ℤ)-1 by omega, init, ← hs h le_rfl]
    rw [← hx]
  let cost := fun C => reverseCost M hE κ D G h (fun l R _ => P l R) m (-1) init C
  have ht (C) : reverseCost M hE κ D G h g m (-1) init C ≤ 2 * cost C +
      (if d ∈ nominalPath M hE κ D (mask G C) h (-(m:ℤ)) then 1 else 0) := by
    unfold g cost
    rw [cost_sum, ← state_eq M hE κ D G h hG m C (le_refl h)]
    exact (sub_le_self _ (pot_nn M hE κ D G q d h V hq0 hq1 _ _)).trans
      (add_le_add le_rfl (pot_le M hE κ D G q d h V hq0 hq1 _ _))
  refine (bitsExpectation_mono q hq0 hq1 univ (fun C _ => ht C)).trans ?_
  rw [bitsExpectation_add, bitsExpectation_mul_left]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 2)) le_rfl
  unfold cost
  simp only [reverseCost_eq_sum, bitsExpectation_sum]
  apply sum_le_sum
  intro i hi
  rw [show (-1:ℤ) - i = -(i:ℤ)-1 by omega]
  refine le_trans (pair_tower M hE κ D G q d h V hG i (-(i:ℤ)-1)).le ?_
  exact bitsExpectation_mono q hq0 hq1 univ (fun C _ => bitsExpectation_mono q hq0 hq1 univ
    (fun T _ => pair_le_win M hE κ D G d h V hG i (by have := mem_range.mp hi; omega) C T))

end
end TightCorner.Zen


