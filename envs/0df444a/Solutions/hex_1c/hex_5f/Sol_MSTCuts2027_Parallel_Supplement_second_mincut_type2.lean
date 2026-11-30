-- Prove2me | solution 1 for MSTCuts2027.Parallel.Supplement.second_mincut_type2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:55:25.307492+00:00
-- url     : https://prove2.me/submissions/d3fb0aab-162f-48e4-ba6f-6eda81fa1123

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_a0.hex_58.Def_MSTCuts2027_Parallel_Supplement_SecondCutModel

open MSTCuts2027.Parallel MSTCuts2027.Parallel.Supplement

section aux
variable {V : Type} [Fintype V]

private theorem lam_le' (F : Finset V → ℝ) {u v : V} {C : Finset V} (h : Separates C u v) :
    lam F u v ≤ F C :=
  csInf_le ((Set.toFinite _).image F).bddBelow ⟨C, h, rfl⟩

private theorem lam_eq' (F : Finset V → ℝ) {u v : V} {C : Finset V} (hC : IsMincut F u v C) :
    lam F u v = F C := by
  apply le_antisymm (lam_le' F hC.1)
  apply le_csInf (s := F '' {D : Finset V | Separates D u v}) ⟨F C, C, hC.1, rfl⟩
  rintro y ⟨D, hD, rfl⟩
  exact hC.2 D hD

private theorem lam2_le' (F : Finset V → ℝ) {u v : V} {C : Finset V} (h : Separates C u v)
    (h' : lam F u v < F C) : lam2 F u v ≤ F C :=
  csInf_le ((Set.toFinite _).image F).bddBelow ⟨C, ⟨h, h'⟩, rfl⟩

private theorem exists_second [DecidableEq V] (F : Finset V → ℝ) {u v : V} {C : Finset V} (h : Separates C u v)
    (h' : lam F u v < F C) : ∃ D, IsSecondMincut F u v D ∧ F D = lam2 F u v := by
  classical
  have hs : ({D : Finset V | Separates D u v ∧ lam F u v < F D} : Set (Finset V)).Nonempty :=
    ⟨C, h, h'⟩
  obtain ⟨D, hD, hm⟩ := Set.exists_min_image _ F (Set.toFinite _) hs
  refine ⟨D, ⟨hD.1, hD.2, fun C' h1 h2 => hm C' ⟨h1, h2⟩⟩, ?_⟩
  apply le_antisymm
  · apply le_csInf (s := F '' {D : Finset V | Separates D u v ∧ lam F u v < F D}) ⟨F D, D, hD, rfl⟩
    rintro y ⟨D', hD', rfl⟩
    exact hm D' hD'
  · exact lam2_le' F hD.1 hD.2

private theorem sep_swap {D : Finset V} {x u v : V} (h1 : Separates D x v) (h2 : ¬ Separates D u v) :
    Separates D x u := by
  unfold Separates at *; tauto

private theorem sep_swap' {D : Finset V} {x u v : V} (h1 : Separates D x u) (h2 : ¬ Separates D u v) :
    Separates D x v := by
  unfold Separates at *; tauto

end aux

theorem solution {V : Type} [Fintype V] [DecidableEq V]
    (F : Finset V → ℝ) (hF : IsSymmetricCutFunction F)
    (u v x : V) (hxu : x ≠ u) (hxv : x ≠ v)
    (h₁ : lam F u v = lam F x u) (h₂ : lam F x u = lam F x v)
    (C : Finset V) (hC : IsSecondMincut F u v C) (hside : x ∈ C ↔ u ∈ C) :
    Xor (lam2 F x v = lam2 F u v ∧ IsSecondMincut F x v C)
      (lam2 F x v < lam2 F u v ∧
        ∀ D : Finset V, IsSecondMincut F x v D ↔ IsSecondMincut F x u D) := by
  have heq : lam F x u = lam F x v := h₂
  have hFC : F C = lam2 F u v := by
    apply le_antisymm (hC.2.2 _ (Classical.choose_spec (exists_second F hC.1 hC.2.1)).1.1
      (Classical.choose_spec (exists_second F hC.1 hC.2.1)).1.2.1 |>.trans
      (le_of_eq (Classical.choose_spec (exists_second F hC.1 hC.2.1)).2))
    exact lam2_le' F hC.1 hC.2.1
  have hCxv : Separates C x v := by
    have h1 := hC.1; revert h1 hside; unfold Separates; tauto
  have hCval : lam F x v < F C := by rw [← heq, ← h₁]; exact hC.2.1
  have hle : lam2 F x v ≤ lam2 F u v := by rw [← hFC]; exact lam2_le' F hCxv hCval
  -- a cut of value strictly between λ(u,v) and λ₂(u,v) does not separate u and v
  have hnsep : ∀ D : Finset V, lam F x v < F D → F D < lam2 F u v → ¬ Separates D u v :=
    fun D hD1 hD2 hs => absurd (lam2_le' F hs (by rw [h₁, heq]; exact hD1)) (not_le.2 hD2)
  rcases lt_or_eq_of_le hle with hlt2 | heq2
  · have hB : ∀ D : Finset V, IsSecondMincut F x v D ↔ IsSecondMincut F x u D := by
      obtain ⟨D0, hD0, hD0v⟩ := exists_second F hCxv hCval
      have hD0lt : F D0 < lam2 F u v := by rw [hD0v]; exact hlt2
      intro D
      constructor
      · intro hD
        have hDlt : F D < lam2 F u v := by
          have := hD.2.2 D0 hD0.1 hD0.2.1; linarith
        have hDxu : Separates D x u := sep_swap hD.1 (hnsep D hD.2.1 hDlt)
        refine ⟨hDxu, by rw [heq]; exact hD.2.1, fun C' h1 h2 => ?_⟩
        by_cases hC' : F C' < lam2 F u v
        · have h3 : Separates C' x v := sep_swap' h1 (hnsep C' (by rw [← heq]; exact h2) hC')
          exact hD.2.2 C' h3 (by rw [← heq]; exact h2)
        · linarith
      · intro hD
        have hD0xu : Separates D0 x u := sep_swap hD0.1 (hnsep D0 hD0.2.1 hD0lt)
        have hDlt : F D < lam2 F u v := by
          have := hD.2.2 D0 hD0xu (by rw [heq]; exact hD0.2.1); linarith
        have hDval : lam F x v < F D := by rw [← heq]; exact hD.2.1
        have hDxv : Separates D x v := sep_swap' hD.1 (hnsep D hDval hDlt)
        refine ⟨hDxv, hDval, fun C' h1 h2 => ?_⟩
        by_cases hC' : F C' < lam2 F u v
        · have h3 : Separates C' x u := sep_swap h1 (hnsep C' h2 hC')
          exact hD.2.2 C' h3 (by rw [heq]; exact h2)
        · linarith
    exact Or.inr ⟨⟨hlt2, hB⟩, fun h => absurd h.1 (ne_of_lt hlt2)⟩
  · have hA : IsSecondMincut F x v C := by
      refine ⟨hCxv, hCval, fun C' h1 h2 => ?_⟩
      rw [hFC, ← heq2]
      exact lam2_le' F h1 h2
    exact Or.inl ⟨⟨heq2, hA⟩, fun h => absurd heq2 (ne_of_lt h.1)⟩
