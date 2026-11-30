-- Prove2me | solution 2 for StrongPerfectGraph.Main.perfect_iff_berge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:54:17.832207+00:00
-- url     : https://prove2.me/submissions/a42e4005-78e3-42fd-8530-16b17e8c3ae2

import Mathlib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_34.hex_b0.Def_StrongPerfectGraph_Main_IsPerfect
import Theorems.hex_e6.hex_0b.Thm_StrongPerfectGraph_Main_perfect_berge
import Theorems.hex_81.hex_b8.Thm_StrongPerfectGraph_Main_basic_perfect
import Theorems.hex_de.hex_e7.Thm_StrongPerfectGraph_Main_complement_perfect
import Theorems.hex_58.hex_0f.Thm_StrongPerfectGraph_Main_minimum_imperfect_no_proper_two_join
import Theorems.hex_8d.hex_aa.Thm_StrongPerfectGraph_Main_minimum_imperfect_no_balanced_skew_partition
import Theorems.hex_9b.hex_f6.Thm_SPGT_berge_structure
import Theorems.hex_a8.hex_67.Thm_SPGT_impoverished_decomposition
import Theorems.hex_c3.hex_68.Thm_SPGT_minimum_imperfect_no_star_cutset
import Theorems.hex_48.hex_6a.Thm_SPGT_minimum_imperfect_no_even_pair
import Theorems.hex_12.hex_95.Thm_SPGT_minimum_imperfect_no_mjoin
import Theorems.hex_88.hex_b8.Thm_SPGT_minimum_imperfect_dominant_pair

open StrongPerfectGraph.Main SPGT

theorem glue_berge_compl {V : Type*} {G : SimpleGraph V} (h : IsBerge G) : IsBerge Gᶜ := by
  refine ⟨h.2, ?_⟩
  rw [compl_compl]; exact h.1

theorem glue_min_compl {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (h : IsMinimumImperfect G) : IsMinimumImperfect Gᶜ := by
  refine ⟨glue_berge_compl h.1, ?_, h.2.2⟩
  intro hP
  apply h.2.1
  have := complement_perfect Gᶜ hP
  rwa [compl_compl] at this

theorem glue_top_perfect {V : Type*} [Fintype V] [DecidableEq V] :
    IsPerfect (⊤ : SimpleGraph V) := by
  apply basic_perfect
  right; left
  rw [compl_top]
  exact ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) (by simp)⟩

theorem glue_core {V : Type*} [Fintype V] [DecidableEq V]
    (hsmall : ∀ n : ℕ, n < Fintype.card V → ∀ H : SimpleGraph (Fin n), IsBerge H → IsPerfect H) :
    ∀ k : ℕ, ∀ G : SimpleGraph V, Gᶜ.edgeSet.ncard = k → IsBerge G → IsPerfect G := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro G hk hB
  by_contra hP
  have hMin : IsMinimumImperfect G := ⟨hB, hP, hsmall⟩
  have hMinC := glue_min_compl hMin
  rcases berge_structure G hB with h | h | h | h | h | ⟨h1, h2⟩
  · exact hP (basic_perfect G h)
  · exact minimum_imperfect_no_proper_two_join G hMin h
  · exact minimum_imperfect_no_proper_two_join Gᶜ hMinC h
  · exact minimum_imperfect_no_mjoin G hMin h
  · exact minimum_imperfect_no_balanced_skew_partition G hMin h
  · rcases impoverished_decomposition G h1 h2 with h | ⟨x, y, h⟩ | ⟨x, y, h⟩ | h
    · exact minimum_imperfect_no_star_cutset G hMin h
    · exact minimum_imperfect_no_even_pair G hMin x y h
    · obtain ⟨hB', hP'⟩ := minimum_imperfect_dominant_pair G hMin x y h
      apply hP'
      refine ih _ ?_ _ rfl hB'
      rw [← hk]
      apply Set.ncard_lt_ncard _ (Set.toFinite _)
      rw [Set.ssubset_iff_of_subset]
      · refine ⟨s(x, y), ?_, ?_⟩
        · rw [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj]
          exact ⟨h.1, h.2.1⟩
        · rw [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj]
          intro ⟨_, hn⟩
          apply hn
          rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
          exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, h.1⟩
      · apply SimpleGraph.edgeSet_mono
        exact compl_le_compl le_sup_left
    · exact hP (h ▸ glue_top_perfect)

theorem glue_fin : ∀ n : ℕ, ∀ H : SimpleGraph (Fin n), IsBerge H → IsPerfect H := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H hB
  exact glue_core (fun m hm => ih m (by simpa using hm)) _ H rfl hB

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : IsPerfect G ↔ IsBerge G := by
  refine ⟨perfect_berge G, fun hB => glue_core (fun n _ => glue_fin n) _ G rfl hB⟩
