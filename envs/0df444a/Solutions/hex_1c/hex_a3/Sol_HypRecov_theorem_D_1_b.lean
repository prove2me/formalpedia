-- Prove2me | solution 1 for HypRecov.theorem_D_1_b
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:32:02.716136+00:00
-- url     : https://prove2.me/submissions/aad93c47-e681-4318-8090-504e25ac6aee

import Mathlib
import Definitions.hex_fb.hex_c4.Def_HypRecov_crisp
import Definitions.hex_68.hex_f5.Def_HypRecov_IsCorrect
import Definitions.hex_64.hex_89.Def_HypRecov_SketchGuarantee

open HypRecov

namespace HypRecov.D1B

theorem crisp_subset {n : ℕ} (E : Finset (Finset (Fin n))) (k : ℕ) : crisp E k ⊆ E := by
  intro e he
  simp only [crisp, Finset.mem_biUnion, bdry, Finset.mem_filter] at he
  obtain ⟨_, _, h, _⟩ := he
  exact h

theorem card_filter_val {n : ℕ} (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun i : Fin n => P i.val)).card = ((Finset.range n).filter P).card := by
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i.isLt, hi⟩
  · rintro ⟨hx, hp⟩; exact ⟨⟨x, hx⟩, hp, rfl⟩

end HypRecov.D1B

theorem solution :
    ∀ n r : ℕ, 2 ≤ r → 2 * r ≤ n →
      ∃ E E' : Finset (Finset (Fin n)), (∀ e ∈ E, e.card = r) ∧ (∀ e ∈ E', e.card = r) ∧
        (∀ A : Finset (Fin n), A.card = 1 →
          (E.filter (fun e => A ⊆ e)).card = (E'.filter (fun e => A ⊆ e)).card) ∧
        crisp E 2 ≠ crisp E' 2 := by
  intro n r hr hn
  classical
  let e1 : Finset (Fin n) := Finset.univ.filter (fun i => i.val < r)
  let e2 : Finset (Fin n) := Finset.univ.filter (fun i => r ≤ i.val ∧ i.val < 2 * r)
  let f1 : Finset (Fin n) := Finset.univ.filter (fun i => i.val < r - 1 ∨ i.val = r)
  let f2 : Finset (Fin n) :=
    Finset.univ.filter (fun i => i.val = r - 1 ∨ (r < i.val ∧ i.val < 2 * r))
  refine ⟨{e1, e2}, {f1, f2}, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · rw [HypRecov.D1B.card_filter_val (fun i => i < r)]
      have : (Finset.range n).filter (fun i => i < r) = Finset.range r := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [this, Finset.card_range]
    · rw [HypRecov.D1B.card_filter_val (fun i => r ≤ i ∧ i < 2 * r)]
      have : (Finset.range n).filter (fun i => r ≤ i ∧ i < 2 * r) = Finset.Ico r (2 * r) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [this, Nat.card_Ico]; omega
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · rw [HypRecov.D1B.card_filter_val (fun i => i < r - 1 ∨ i = r)]
      have : (Finset.range n).filter (fun i => i < r - 1 ∨ i = r) =
          insert r (Finset.range (r - 1)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]; omega
      rw [this, Finset.card_insert_of_notMem (by simp), Finset.card_range]; omega
    · rw [HypRecov.D1B.card_filter_val (fun i => i = r - 1 ∨ (r < i ∧ i < 2 * r))]
      have : (Finset.range n).filter (fun i => i = r - 1 ∨ (r < i ∧ i < 2 * r)) =
          insert (r - 1) (Finset.Ioo r (2 * r)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
        omega
      rw [this, Finset.card_insert_of_notMem (by simp), Nat.card_Ioo]; omega
  · intro A hA
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hA
    simp only [Finset.singleton_subset_iff]
    rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton,
      Finset.filter_singleton]
    have hv := v.isLt
    simp only [e1, e2, f1, f2, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> first | omega | simp
  · intro h
    have h0 : (⟨0, by omega⟩ : Fin n) ∈ e1 := by simp [e1]; omega
    have h1 : (⟨1, by omega⟩ : Fin n) ∈ e1 := by simp [e1]; omega
    have hb : bdry ({e1, e2} : Finset (Finset (Fin n))) {⟨0, by omega⟩} = {e1} := by
      ext e
      simp only [bdry, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, ⟨x, hx⟩, _⟩
        · rfl
        · exfalso
          simp only [Finset.mem_inter, Finset.mem_singleton, e2, Finset.mem_filter,
            Finset.mem_univ, true_and] at hx
          obtain ⟨⟨hx1, _⟩, rfl⟩ := hx
          simp at hx1; omega
      · rintro rfl
        refine ⟨Or.inl rfl, ⟨⟨0, by omega⟩, by simp [h0]⟩, ⟨⟨1, by omega⟩, ?_⟩⟩
        simp only [Finset.mem_sdiff, Finset.mem_singleton]
        refine ⟨h1, ?_⟩
        intro h'; simp [Fin.ext_iff] at h'
    have hc : e1 ∈ crisp ({e1, e2} : Finset (Finset (Fin n))) 2 := by
      simp only [crisp, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨{⟨0, by omega⟩}, by simp [cut, hb], by rw [hb]; simp⟩
    rw [h] at hc
    have hs := HypRecov.D1B.crisp_subset _ _ hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with hs | hs
    · have hm : (⟨r - 1, by omega⟩ : Fin n) ∈ e1 := by simp [e1]; omega
      rw [hs] at hm; simp [f1] at hm; omega
    · rw [hs] at h0; simp [f2] at h0; omega
