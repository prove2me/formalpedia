-- Prove2me | solution 1 for P07EightVariableQuarticRankUpperBound
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-05T16:35:05.258213+00:00
-- url     : https://prove2.me/submissions/690f6040-bd5a-42c6-bc83-62d708c99bec

import Definitions.hex_53.hex_ba.Def_P07QuarticMultiplication
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace P07GlobalUpper

private def small : Finset Support := Finset.univ.filter (fun s => s.card ≤ 2)
private def large : Finset Support := Finset.univ.filter (fun s => 7 ≤ s.card)

private theorem small_card : small.card = 37 := by decide
private theorem large_card : large.card = 9 := by decide

private theorem support_bound (f : Support → F2) (input output : Support)
    (hinput : input ∉ small) (hnz : multiplication f output input ≠ 0) :
    output ∈ large := by
  simp only [small, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hinput
  simp only [large, Finset.mem_filter, Finset.mem_univ, true_and]
  have hh : input ⊆ output ∧ (output \ input).card = 4 := by
    by_contra h
    simp [multiplication, h] at hnz
  have hinter : output ∩ input = input := Finset.inter_eq_right.mpr hh.1
  have hc := Finset.card_sdiff_add_card_inter output input
  rw [hinter, hh.2] at hc
  omega

/-- Every quartic multiplication map in eight square-zero variables has rank
    at most 46, independently of any effectiveness assumption. -/
theorem rank_at_most_forty_six (f : Support → F2) : (multiplication f).rank ≤ 46 := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let gen : (↥small ⊕ ↥large) → (Support → F2) := Sum.elim
    (fun j => (multiplication f).col j.1)
    (fun i => Pi.single i.1 1)
  let S := Submodule.span F2 (Set.range gen)
  have hspan (j : Support) : (multiplication f).col j ∈ S := by
    by_cases hj : j ∈ small
    · exact Submodule.subset_span ⟨Sum.inl ⟨j, hj⟩, rfl⟩
    · have he : (multiplication f).col j =
          ∑ i ∈ large, (multiplication f i j) • (Pi.single i 1 : Support → F2) := by
        funext i
        simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col]
        change multiplication f i j =
          ∑ b ∈ large, multiplication f b j • ((Pi.single b (1 : F2) : Support → F2) i)
        by_cases hi : i ∈ large
        · rw [Finset.sum_eq_single i]
          · simp [hi]
          · intro b hb hne
            simp [Pi.single_apply, hne]
          · intro hnot
            exact (hnot hi).elim
        · have hz : multiplication f i j = 0 := by
            by_contra hn
            exact hi (support_bound f j i hj hn)
          rw [hz]
          symm
          apply Finset.sum_eq_zero
          intro b hb
          have hne : b ≠ i := by
            intro heq
            subst b
            exact hi hb
          simp [Pi.single_apply, hne]
      rw [he]
      apply Submodule.sum_mem
      intro i hi
      apply Submodule.smul_mem
      exact Submodule.subset_span ⟨Sum.inr ⟨i, hi⟩, rfl⟩
  rw [Matrix.rank_eq_finrank_span_cols]
  calc
    _ ≤ Module.finrank F2 S := by
      refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
      rintro _ ⟨j, rfl⟩
      exact hspan j
    _ ≤ Fintype.card (↥small ⊕ ↥large) := by
      simpa only [S, Set.finrank] using (finrank_range_le_card (R := F2) gen)
    _ = 46 := by simp [Fintype.card_sum, small_card, large_card]

end P07GlobalUpper

theorem solution : ∀ f : P07GlobalUpper.Support → ZMod 2,
    (P07GlobalUpper.multiplication f).rank ≤ 46 :=
  P07GlobalUpper.rank_at_most_forty_six

#print axioms solution
