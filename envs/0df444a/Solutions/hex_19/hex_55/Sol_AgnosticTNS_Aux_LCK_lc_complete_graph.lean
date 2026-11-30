-- Prove2me | solution 1 for AgnosticTNS.Aux.LCK.lc_complete_graph
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:48:17.11288+00:00
-- url     : https://prove2.me/submissions/1093115b-7060-4c61-acc8-7eb3d7ddc029

import Mathlib
import Definitions.hex_36.hex_f1.Def_AgnosticTNS_Supplement_lcGraph

namespace AgnosticTNS.Aux.LCKpf
open AgnosticTNS AgnosticTNS.Supplement

/-- The one-step learning sequence `S_1 = F_1 = V`, `I_1 = ∅`. -/
def oneStep (n : ℕ) (hn : 0 < n) : LearningSequence n where
  L := 1
  L_pos := Nat.one_pos
  S := fun _ => Finset.univ
  I := fun _ => ∅
  F := fun _ => Finset.univ
  S_nonempty := fun _ => Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  I_lt := by simp
  S_eq := by simp
  F_disjoint_S := by simp
  S_disjoint := by simp
  F_disjoint := by intro i j h; exact absurd (Subsingleton.elim i j) h
  parent_unique := by intro j hj; exact absurd (by omega) hj
  root_no_parent := by simp
  S_root := rfl

lemma cut_univ {n : ℕ} (G : SimpleGraph (Fin n)) : cut G Finset.univ = ∅ := by
  classical
  unfold cut
  ext e
  simp

lemma oneStep_lc (n : ℕ) (hn : 0 < n) :
    lcSeq 2 (oneStep n hn) (rr (⊤ : SimpleGraph (Fin n)) 2 (oneStep n hn)) = n := by
  unfold lcSeq aR rr
  simp [oneStep, cut_univ]
  exact Finset.sup_const Finset.univ_nonempty _

/-- In `K_n`, a set `S` containing `u₀` has at least `n - |S|` cut edges. -/
lemma card_cut_top_ge {n : ℕ} (S : Finset (Fin n)) (u₀ : Fin n) (hu : u₀ ∈ S) :
    n - S.card ≤ (cut (⊤ : SimpleGraph (Fin n)) S).card := by
  classical
  have hc : (Finset.univ \ S).card = n - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  rw [← hc, ← Finset.card_attach (s := Finset.univ \ S)]
  refine Finset.card_le_card_of_injOn
    (fun v : {v // v ∈ Finset.univ \ S} =>
      (⟨s(u₀, v.1), by
        have hv := v.2
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hv
        simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
        rintro h; exact hv (h ▸ hu)⟩ : (⊤ : SimpleGraph (Fin n)).edgeSet)) ?_ ?_
  · intro v _
    have hv := v.2
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hv
    simp only [Finset.mem_coe, cut, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨u₀, hu, v.1, hv, rfl⟩
  · intro v _ w _ hvw
    simp only [Subtype.mk.injEq] at hvw
    apply Subtype.ext
    rcases Sym2.eq_iff.mp hvw with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1

lemma lc_ge {n : ℕ} (Ls : LearningSequence n) :
    n ≤ lcSeq 2 Ls (rr (⊤ : SimpleGraph (Fin n)) 2 Ls) := by
  classical
  set i0 : Fin Ls.L := ⟨0, Ls.L_pos⟩
  have hI : Ls.I i0 = ∅ := by
    ext j; simp only [Finset.notMem_empty, iff_false]
    intro hj; have := Ls.I_lt i0 j hj
    exact absurd this (by simp [i0, Fin.lt_def])
  have hS : Ls.S i0 = Ls.F i0 := by rw [Ls.S_eq i0, hI]; simp
  obtain ⟨u₀, hu⟩ := Ls.S_nonempty i0
  have hcut := card_cut_top_ge (Ls.S i0) u₀ hu
  have hle : (Ls.S i0).card ≤ n := by
    simpa using Finset.card_le_univ (Ls.S i0)
  have hstep : aR 2 Ls (rr (⊤ : SimpleGraph (Fin n)) 2 Ls) i0 +
      Nat.clog 2 (rr (⊤ : SimpleGraph (Fin n)) 2 Ls i0) ≤
      lcSeq 2 Ls (rr (⊤ : SimpleGraph (Fin n)) 2 Ls) := by
    unfold lcSeq
    exact Finset.le_sup (f := fun i => aR 2 Ls (rr (⊤ : SimpleGraph (Fin n)) 2 Ls) i +
      Nat.clog 2 (rr (⊤ : SimpleGraph (Fin n)) 2 Ls i)) (Finset.mem_univ i0)
  have hval : aR 2 Ls (rr (⊤ : SimpleGraph (Fin n)) 2 Ls) i0 +
      Nat.clog 2 (rr (⊤ : SimpleGraph (Fin n)) 2 Ls i0) =
      (Ls.S i0).card + (cut (⊤ : SimpleGraph (Fin n)) (Ls.S i0)).card := by
    unfold aR rr
    rw [hI, Finset.sum_empty, add_zero, Nat.clog_pow 2 _ (by norm_num), hS]
  omega

end AgnosticTNS.Aux.LCKpf

open AgnosticTNS AgnosticTNS.Supplement AgnosticTNS.Aux.LCKpf in
theorem solution (n : ℕ) : lcGraph 2 (⊤ : SimpleGraph (Fin n)) 2 = n := by
  unfold lcGraph
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : {c | ∃ Ls : LearningSequence 0,
        lcSeq 2 Ls (rr (⊤ : SimpleGraph (Fin 0)) 2 Ls) = c} = ∅ := by
      ext c
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨Ls, -⟩
      obtain ⟨x, _⟩ := Ls.S_nonempty ⟨0, Ls.L_pos⟩
      exact x.elim0
    rw [h0, Nat.sInf_empty]
  · apply le_antisymm
    · exact Nat.sInf_le ⟨oneStep n hn, oneStep_lc n hn⟩
    · refine le_csInf ?_ ?_
      · exact ⟨n, oneStep n hn, oneStep_lc n hn⟩
      rintro c ⟨Ls, rfl⟩
      exact lc_ge Ls
