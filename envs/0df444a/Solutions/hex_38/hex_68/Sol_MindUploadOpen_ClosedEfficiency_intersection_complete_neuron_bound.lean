-- Prove2me | solution 1 for MindUploadOpen.ClosedEfficiency.intersection_complete_neuron_bound
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:07:38.833307+00:00
-- url     : https://prove2.me/submissions/c9bc631e-2d3c-4fd3-9c8f-7b2a95cb92d2

import Definitions.hex_ec.hex_8c.Def_MOP_ClosedEfficiency
import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MindUploadOpen.ConvexCodes MindUploadOpen.SparseDimensions MindUploadOpen.ClosedEfficiency
open Set
open scoped BigOperators

private noncomputable def indicatorWord {n : ℕ} (σ : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ σ then 1 else 0

private noncomputable def pointWord {m : ℕ} (σ : Finset (Fin (m + 1))) : Space m :=
  fun a => indicatorWord σ a.succ - indicatorWord σ 0

private noncomputable def liftedScore {m : ℕ} (x : Space m) (i : Fin (m + 1)) : ℝ :=
  Fin.cons (α := fun _ => ℝ) 0 x i

private theorem score_word {m : ℕ} (σ : Finset (Fin (m + 1))) (i : Fin (m + 1)) :
    liftedScore (pointWord σ) i = indicatorWord σ i - indicatorWord σ 0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [liftedScore]
  · rfl

private theorem score_sum {m : ℕ} {ι : Type*} (S : Finset ι) (w : ι → ℝ) (z : ι → Space m)
    (i : Fin (m + 1)) :
    liftedScore (∑ l ∈ S, w l • z l) i = ∑ l ∈ S, w l * liftedScore (z l) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [liftedScore]
  · simp [liftedScore, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private noncomputable def wordInter {n : ℕ} {ι : Type*}
    (T : Finset ι) (z : ι → Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => ∀ j ∈ T, i ∈ z j)

private theorem mem_wordInter {n : ℕ} {ι : Type*} (T : Finset ι)
    (z : ι → Finset (Fin n)) (i : Fin n) :
    i ∈ wordInter T z ↔ ∀ j ∈ T, i ∈ z j := by
  classical
  simp [wordInter]

private theorem finite_inter_mem {n : ℕ} {ι : Type*} (C : Code n)
    (hC : IntersectionComplete C) (z : ι → Finset (Fin n)) (hz : ∀ j, z j ∈ C)
    (T : Finset ι) (hT : T.Nonempty) :
    wordInter T z ∈ C := by
  classical
  revert hT
  induction T using Finset.induction_on with
  | empty => intro h; simp at h
  | @insert a T ha ih =>
    intro _
    by_cases h : T.Nonempty
    · have heq : wordInter (insert a T) z = z a ∩ wordInter T z := by
        ext i
        simp [mem_wordInter]
      rw [heq]
      exact hC _ (hz a) _ (ih h)
    · have he := Finset.not_nonempty_iff_eq_empty.mp h
      subst T
      have heq : wordInter (insert a ∅) z = z a := by ext i; simp [mem_wordInter]
      rw [heq]
      exact hz a

private theorem closed_at_predecessor (m : ℕ) (hm : 0 < m)
    (C : Code (m + 1)) (hEmpty : ∅ ∈ C) (hC : IntersectionComplete C) :
    ClosedConvexIn (m + 1) m C := by
  classical
  let V (i : Fin (m + 1)) : Set (Space m) :=
    pointWord '' {σ : Finset (Fin (m + 1)) | σ ∈ C ∧ i ∈ σ}
  let U (i : Fin (m + 1)) := convexHull ℝ (V i)
  have hfinite (i : Fin (m + 1)) : (V i).Finite := (Set.toFinite _).image _
  have hscore (i j : Fin (m + 1)) (x : Space m) (hx : x ∈ U i) :
      liftedScore x j ≤ liftedScore x i := by
    obtain ⟨ι, _, w, z, hw, _, hz, hs⟩ := mem_convexHull_iff_exists_fintype.mp hx
    rw [← hs, score_sum, score_sum]
    apply Finset.sum_le_sum
    intro k _
    obtain ⟨σ, ⟨_, hi⟩, heq⟩ := hz k
    rw [← heq]
    apply mul_le_mul_of_nonneg_left _ (hw k)
    rw [score_word, score_word]
    by_cases hj : j ∈ σ <;> simp [indicatorWord, hi, hj]
  have hnmem (x : Space m) (i : Fin (m + 1)) (hx : x ∈ U i) :
      ∃ S : Finset (Fin (m + 1)), S ∈ C ∧ ∀ j, x ∈ U j ↔ j ∈ S := by
    obtain ⟨ι, hι, w, z, hw, hws, hz, hs⟩ := mem_convexHull_iff_exists_fintype.mp hx
    choose τ hτ hzt using hz
    let K := Finset.univ.filter (fun k => 0 < w k)
    have hK : K.Nonempty := by
      by_contra! h
      have hwz : ∀ k, w k = 0 := by
        intro k
        refine le_antisymm ?_ (hw k)
        apply le_of_not_gt
        intro hp
        have hk : k ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hp⟩
        simp [h] at hk
      simp [hwz] at hws
    have hKsum : ∑ k ∈ K, w k = 1 := by
      rw [← hws, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : 0 < w k
      · simp [h]
      · have h0 : w k = 0 := le_antisymm (le_of_not_gt h) (hw k)
        simp [h0]
    have hKz : ∑ k ∈ K, w k • z k = x := by
      rw [← hs, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : 0 < w k
      · simp [h]
      · have h0 : w k = 0 := le_antisymm (le_of_not_gt h) (hw k)
        simp [h0]
    let S := wordInter K τ
    have hS : S ∈ C := by
      exact finite_inter_mem (n := m + 1) C hC τ (fun k => (hτ k).1) K hK
    refine ⟨S, hS, ?_⟩
    intro j
    constructor
    · intro hj
      apply (mem_wordInter K τ j).mpr
      intro k hk
      by_contra he
      have hlt : liftedScore x j < liftedScore x i := by
        rw [← hs, score_sum, score_sum]
        apply Finset.sum_lt_sum
        · intro l _
          apply mul_le_mul_of_nonneg_left _ (hw l)
          rw [← hzt l, score_word, score_word]
          by_cases h : j ∈ τ l <;> simp [indicatorWord, (hτ l).2, h]
        · refine ⟨k, Finset.mem_univ k, mul_lt_mul_of_pos_left ?_ (Finset.mem_filter.mp hk).2⟩
          rw [← hzt k, score_word, score_word]
          simp [indicatorWord, (hτ k).2, he]
      exact (not_lt_of_ge (hscore j i x hj)) hlt
    · intro hj
      have hmem : ∀ k ∈ K, z k ∈ V j := by
        intro k hk
        exact ⟨τ k, ⟨(hτ k).1, (mem_wordInter K τ j).mp hj k hk⟩, hzt k⟩
      rw [← hKz]
      rw [← Finset.centerMass_eq_of_sum_1 _ _ hKsum]
      exact K.centerMass_mem_convexHull (fun k _ => hw k) (by rw [hKsum]; exact zero_lt_one) hmem
  refine ⟨U, fun i => ⟨(hfinite i).isClosed_convexHull ℝ, convex_convexHull ℝ _⟩, ?_⟩
  ext σ
  constructor
  · rintro ⟨x, hx⟩
    by_cases hσ : σ.Nonempty
    · obtain ⟨i, hi⟩ := hσ
      obtain ⟨S, hS, hxS⟩ := hnmem x i ((hx i).mpr hi)
      have hEq : S = σ := Finset.ext fun k => (hxS k).symm.trans (hx k)
      exact hEq ▸ hS
    · have hEq := Finset.not_nonempty_iff_eq_empty.mp hσ
      exact hEq.symm ▸ hEmpty
  · intro hσ
    by_cases h : σ.Nonempty
    · refine ⟨pointWord σ, fun i => ?_⟩
      constructor
      · intro hi
        by_contra hni
        obtain ⟨j, hj⟩ := h
        have ht := hscore i j (pointWord σ) hi
        rw [score_word, score_word] at ht
        simp [indicatorWord, hni, hj] at ht
        linarith
      · intro hi
        exact subset_convexHull ℝ (V i) ⟨σ, ⟨hσ, hi⟩, rfl⟩
    · have hEg := Finset.not_nonempty_iff_eq_empty.mp h
      subst σ
      let x : Space m := fun _ => 2
      let a : Fin m := ⟨0, hm⟩
      refine ⟨x, fun i => ?_⟩
      simp only [Finset.notMem_empty, iff_false]
      intro hi
      obtain ⟨ι, _, w, z, hw, hws, hz, hs⟩ := mem_convexHull_iff_exists_fintype.mp hi
      have H : x a ≤ 1 := by
        rw [← hs, Finset.sum_apply, ← hws]
        apply Finset.sum_le_sum
        intro l _
        obtain ⟨c, _, heq⟩ := hz l
        rw [← heq]
        simp only [Pi.smul_apply, smul_eq_mul]
        have hh : pointWord c a ≤ 1 := by
          dsimp [pointWord, indicatorWord]
          split <;> split <;> norm_num
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (hw l)
      change (2 : ℝ) ≤ 1 at H
      linarith

theorem solution (n : ℕ) (hn : 2 ≤ n) (C : Code n) (hEmpty : ∅ ∈ C)
    (hComplete : IntersectionComplete C) :
    ∃ d : ℕ, d ≤ n - 1 ∧ ClosedDimExactly n d C := by
  have hbound : ClosedConvexIn n (n - 1) C := by
    cases n with
    | zero => omega
    | succ m =>
      have hm : 0 < m := by omega
      exact closed_at_predecessor m hm C hEmpty hComplete
  let T := {d : ℕ | ClosedConvexIn n d C}
  have hT : T.Nonempty := ⟨n-1, hbound⟩
  refine ⟨sInf T, Nat.sInf_le (show n-1 ∈ T from hbound), Nat.sInf_mem hT, ?_⟩
  intro e he hn'
  exact (not_lt_of_ge (Nat.sInf_le (show e ∈ T from hn'))) he
