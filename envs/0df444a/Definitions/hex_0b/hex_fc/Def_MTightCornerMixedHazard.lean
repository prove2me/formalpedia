-- Prove2me | Definitions.hex_0b.hex_fc.Def_MTightCornerMixedHazard
-- name    : MTightCornerMixedHazard
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:22:47.725767+00:00
-- url     : https://prove2.me/theorems/0bfc2ba0-df9e-5689-ba93-5b4ca4920862
-- title:
--   Matroid prophet module Submission.TightCorner.MixedHazard
-- statement:
--   Module `Submission.TightCorner.MixedHazard` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/MixedHazard.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_43.hex_3e.Def_MTightCornerMixedReset
import Definitions.hex_fd.hex_d8.Def_MOAIProbabilityMatroidProphetSafeStatistics

namespace TightCorner.Zen
open OAI.MatroidProphet Finset
attribute [local instance] Classical.propDecidable
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (M : Matroid α) (hE : M.E = Set.univ) (κ : ℕ) (D : ℕ → Set α) (G : ℕ → Finset α)
variable (q : α → ℝ) (d : α) (h : ℕ) (V : Set α)

def covered (k : ℤ) (S : ℕ → Set α) (C : Finset α) : Prop :=
  d ∈ M.closure (reverseNominal M hE κ D (fun j => (C : Set α) ∩ (G j : Set α)) S k h ∪ V)

def sHaz (k : ℤ) (S : ℕ → Set α) : ℝ := bitsFailure (covered M hE κ D G d h V k S) q univ ∅

def pot (k : ℤ) (S : ℕ → Set α) : ℝ := if d ∈ S h then
  reverseHazard M hE κ D G q d h k S * sHaz M hE κ D G q d h V k S else 0

def hole (X Y : Set α) : ℝ := if d ∈ X then (if d ∈ M.closure (Y ∪ V) then 0 else 1) else 0

variable (hG : Pairwise (fun i j => Disjoint (G i) (G j)))
variable (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∀ e, q e ≤ 1)

include hq0 hq1 in
theorem pot_nn (k : ℤ) (S : ℕ → Set α) : 0 ≤ pot M hE κ D G q d h V k S := by
  unfold pot sHaz reverseHazard
  split; exact mul_nonneg (bitsFailure_nonneg _ q hq0 hq1 _ _) (bitsFailure_nonneg _ q hq0 hq1 _ _)
  exact le_rfl

include hq0 hq1 in
theorem pot_le (k : ℤ) (S : ℕ → Set α) : pot M hE κ D G q d h V k S ≤ if d ∈ S h then 1 else 0 := by
  unfold pot sHaz reverseHazard
  split
  · exact mul_le_one₀ (bitsFailure_le_one _ q hq0 hq1 _ _) (bitsFailure_nonneg _ q hq0 hq1 _ _)
      (bitsFailure_le_one _ q hq0 hq1 _ _)
  · exact le_rfl

include hG hq0 hq1 in
private theorem depleted (k : ℤ) (S : ℕ → Set α) (closed : ReverseClosed M hE κ D k S) (C : Finset α)
    (E : Set α → Prop) [DecidablePred E] (hE' : Monotone E) :
    let tree := reverseStepTree M hE κ k D S G h
    let test := fun (l : ℤ) (R : ℕ → Set α) (T : Finset α) =>
      E (reverseNominal M hE κ D (fun i => (T : Set α) ∩ (G i : Set α)) R l h)
    bitsFailure (test k S) q (univ \ tree.queried C) ∅ ≤ bitsFailure (test (k-1) (tree.run C)) q univ ∅ := by
  intro tree test
  let R := tree.run C
  let W := univ \ tree.queried C
  let next := reverseStepTree M hE κ (k-1) D R G h
  have hf : next.Fresh W := reverseStepTree_fresh M hE κ (k-1) D R G h hG W
    (reverseStepTree_remaining M hE κ k D S G h hG univ (fun _ _ => subset_univ _) closed C)
  have eq (T : Finset α) : next.run T h =
      reverseNominal M hE κ D (fun i => (T : Set α) ∩ (G i : Set α)) R (k-1) h :=
    reverseStepTree_run_coordinate M hE κ (k-1) D R G h hG T le_rfl
  unfold bitsFailure
  simp only [test, empty_union, ← show R = tree.run C from rfl, ← eq]
  rw [bitsExpectation_restrict q univ W (subset_univ _) _ (by
    intro T T' hagree
    rw [next.run_congr W T T' hf hagree])]
  apply bitsExpectation_mono q hq0 hq1
  intro T _
  have hsub : next.run T h ⊆
      reverseNominal M hE κ D (fun j => (T : Set α) ∩ (G j : Set α)) S k h := by
    rw [eq]
    exact reverseNominal_mono M hE κ D _ _ R S (by omega)
      (fun _ => Set.Subset.rfl) (reverseStepTree_contracts M hE κ k D S G h closed C) h
  split_ifs with ha hb hc <;> first | norm_num | exact False.elim (ha (hE' hsub hc))
  exact False.elim (ha (hE' hsub hc))

include hG hq0 hq1 in
theorem mixed_step (k : ℤ) (S : ℕ → Set α) (closed : ReverseClosed M hE κ D k S) :
    let tree := reverseStepTree M hE κ k D S G h
    let P := pot M hE κ D G q d h V
    bitsExpectation q univ (fun C => hole M d V (S h) (tree.run C h)) ≤
      P k S + bitsExpectation q univ (fun C => P (k-1) (tree.run C)) := by
  intro tree P
  have hp := bitsExpectation_nonneg q hq0 hq1 univ (f := fun C => P (k-1) (tree.run C))
    (fun C _ => pot_nn M hE κ D G q d h V hq0 hq1 _ _)
  by_cases hd : d ∈ S h
  · let A := reverseStayEvent M hE κ D S G k d h
    let B := covered M hE κ D G d h V k S
    have mono : Monotone (fun X : Set α => d ∈ M.closure (X ∪ V)) :=
      fun _ _ hx hd' => M.closure_mono (Set.union_subset_union hx Set.Subset.rfl) hd'
    have hB : Monotone B := by
      intro C C' hC
      exact mono (reverseNominal_mono M hE κ D _ _ S S le_rfl
        (fun j => Set.inter_subset_inter_left (G j : Set α) (show (C : Set α) ⊆ C' from hC)) (fun _ => Set.Subset.rfl) h)
    have hAB (C) : A C → B C := fun hc => M.mem_closure_of_mem (Or.inl hc) (by simp [hE])
    have he (C) : tree.run C h = reverseNominal M hE κ D (fun j => (C : Set α) ∩ (G j : Set α)) S k h :=
      reverseStepTree_run_coordinate M hE κ k D S G h hG C le_rfl
    have hs (C : Finset α) (_ : C ⊆ univ) : d ∈ tree.run C h ↔ A C := by rw [he]; rfl
    have ht := reveal_mixed A B (reverseStayEvent_mono M hE κ D S G k d h) hB hAB
      q hq0 hq1 (fun R : ℕ → Set α => d ∈ R h) tree univ
      (reverseStepTree_fresh M hE κ k D S G h hG univ (fun _ _ => subset_univ _)) hs
    have hl : bitsExpectation q univ (fun C => hole M d V (S h) (tree.run C h)) =
        bitsFailure B q univ ∅ := by
      simp only [hole, hd, ite_true, he, bitsFailure, empty_union, B, covered]
    rw [hl]
    have hx : P k S = bitsFailure A q univ ∅ * bitsFailure B q univ ∅ := by
      simp only [P, pot, hd, ite_true]; rfl
    rw [hx]
    rw [← sub_le_iff_le_add', show bitsFailure B q univ ∅ - bitsFailure A q univ ∅ * bitsFailure B q univ ∅ =
      bitsFailure B q univ ∅ * (1 - bitsFailure A q univ ∅) by ring]
    apply ht.trans
    apply bitsExpectation_mono q hq0 hq1
    intro C _
    unfold P pot
    split
    · exact mul_le_mul
        (depleted M hE κ D G q h hG hq0 hq1 k S closed C (fun X => d ∈ X) (fun _ _ h hd' => h hd'))
        (depleted M hE κ D G q h hG hq0 hq1 k S closed C _ mono)
        (bitsFailure_nonneg _ q hq0 hq1 _ _) (bitsFailure_nonneg _ q hq0 hq1 _ _)
    · exact le_rfl
  · simpa only [hole,hd,ite_false,bitsExpectation_const] using
      (add_nonneg (pot_nn M hE κ D G q d h V hq0 hq1 k S) hp)

end
end TightCorner.Zen


