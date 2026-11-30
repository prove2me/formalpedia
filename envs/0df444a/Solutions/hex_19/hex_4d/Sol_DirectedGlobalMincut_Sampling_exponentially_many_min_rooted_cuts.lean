-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.exponentially_many_min_rooted_cuts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:20:08.027759+00:00
-- url     : https://prove2.me/submissions/3bf27015-4219-4e5b-8b48-d3c59d58263e

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace EMC

variable {n m : ℕ}

lemma tree_reach (G : DirectedGlobalMincut.Sampling.Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T) (v : Fin n) :
    Relation.ReflTransGen (fun x y => ∃ a ∈ T, G.tail a = x ∧ G.head a = y) r v := by
  obtain ⟨A, hV, hr, hA⟩ := hT
  have := A.reach v (by rw [hV]; exact Finset.mem_univ _)
  rw [hr, hA] at this; exact this

lemma tree_subset (G : DirectedGlobalMincut.Sampling.Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T) :
    T ⊆ G.arcs := by
  obtain ⟨A, _, _, hA⟩ := hT; rw [← hA]; exact A.arcs_subset

lemma tree_enters (G : DirectedGlobalMincut.Sampling.Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (S : Finset (Fin n)) (hS : IsRootedCut r S) : 1 ≤ (T ∩ G.enteringArcs S).card := by
  obtain ⟨⟨v, hv⟩, hr⟩ := hS
  have key : ∀ x, Relation.ReflTransGen (fun x y => ∃ a ∈ T, G.tail a = x ∧ G.head a = y) r x →
      x ∈ S → ∃ a ∈ T, G.tail a ∉ S ∧ G.head a ∈ S := by
    intro x hx
    induction hx with
    | refl => intro h; exact absurd h hr
    | @tail y z _ hyz ih =>
      intro hz
      obtain ⟨a, ha, h1, h2⟩ := hyz
      by_cases hy : y ∈ S
      · exact ih hy
      · exact ⟨a, ha, h1 ▸ hy, h2 ▸ hz⟩
  obtain ⟨a, ha, h1, h2⟩ := key v (tree_reach G r T hT v) hv
  apply Finset.card_pos.2
  refine ⟨a, Finset.mem_inter.2 ⟨ha, ?_⟩⟩
  simp only [Digraph.enteringArcs, Finset.mem_filter]
  exact ⟨tree_subset G r T hT ha, h1, h2⟩



def tl (k : ℕ) (e : Fin (k + 1)) : Fin (k + 2) := ⟨if e.val = 0 then 0 else 1, by split_ifs <;> omega⟩
def hd (k : ℕ) (e : Fin (k + 1)) : Fin (k + 2) := ⟨e.val + 1, by omega⟩

def G (k : ℕ) : DirectedGlobalMincut.Sampling.Graph (k + 2) (k + 1) := ⟨tl k, hd k, Finset.univ⟩

def cut (k : ℕ) (A : Finset (Fin k)) : Finset (Fin (k + 2)) :=
  insert ⟨1, by omega⟩ (A.map ⟨fun j => ⟨j.val + 2, by omega⟩, fun a b h => by
    simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)⟩)

lemma mem_cut (k : ℕ) (A : Finset (Fin k)) (v : Fin (k + 2)) :
    v ∈ cut k A ↔ v.val = 1 ∨ ∃ j ∈ A, v.val = j.val + 2 := by
  unfold cut
  simp only [Finset.mem_insert, Finset.mem_map]
  constructor
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · left; rfl
    · right; exact ⟨j, hj, rfl⟩
  · rintro (h | ⟨j, hj, h⟩)
    · left; exact Fin.ext h
    · right; exact ⟨j, hj, Fin.ext h.symm⟩

lemma isTree_of (k : ℕ) (R : Finset (Fin (k + 1))) (h1 : ∀ a ∈ R, (G k).head a ≠ 0)
    (h2 : ∀ v : Fin (k + 2), v ≠ 0 → ∃! a, a ∈ R ∧ (G k).head a = v)
    (h3 : ∀ v : Fin (k + 2),
      Relation.ReflTransGen (fun x y => ∃ a ∈ R, (G k).tail a = x ∧ (G k).head a = y) 0 v) :
    IsTree (G k) 0 R :=
  ⟨{ verts := Finset.univ, arcs := R, root := 0,
     arcs_subset := fun a _ => Finset.mem_univ a,
     tail_mem := fun a _ => Finset.mem_univ _,
     head_mem := fun a _ => Finset.mem_univ _,
     root_mem := Finset.mem_univ _,
     root_inDeg := h1,
     inDeg_one := fun v _ hv => h2 v hv,
     reach := fun v _ => h3 v }, rfl, rfl, rfl⟩

lemma isTree (k : ℕ) : IsTree (G k) 0 Finset.univ := by
  apply isTree_of
  · intro a _ h
    have := congrArg Fin.val h
    simp [G, hd] at this
  · intro v hv
    have hv0 : v.val ≠ 0 := fun h => hv (Fin.ext h)
    refine ⟨⟨v.val - 1, by omega⟩, ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · apply Fin.ext; simp [G, hd]; omega
    · rintro a ⟨-, ha⟩
      have := congrArg Fin.val ha
      simp [G, hd] at this
      apply Fin.ext; simp; omega
  · intro v
    have e1 : Relation.ReflTransGen (fun x y => ∃ a ∈ (Finset.univ : Finset (Fin (k + 1))),
        (G k).tail a = x ∧ (G k).head a = y) 0 ⟨1, by omega⟩ :=
      Relation.ReflTransGen.single ⟨0, Finset.mem_univ _, by
        apply Fin.ext; simp [G, tl], by apply Fin.ext; simp [G, hd]⟩
    by_cases h0 : v.val = 0
    · have : v = 0 := Fin.ext h0
      rw [this]
    · by_cases h1 : v.val = 1
      · have : v = ⟨1, by omega⟩ := Fin.ext h1
        rw [this]; exact e1
      · refine e1.tail ⟨⟨v.val - 1, by omega⟩, Finset.mem_univ _, ?_, ?_⟩
        · apply Fin.ext; simp [G, tl]; omega
        · apply Fin.ext; simp [G, hd]; omega

lemma respects (k : ℕ) (A : Finset (Fin k)) :
    IsRootedCut 0 (cut k A) ∧ OneRespects (G k) Finset.univ (cut k A) := by
  refine ⟨⟨⟨⟨1, by omega⟩, (mem_cut k A _).2 (Or.inl rfl)⟩, fun h => ?_⟩, ?_⟩
  · rcases (mem_cut k A 0).1 h with h | ⟨j, _, h⟩ <;> simp at h
  · unfold OneRespects
    rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext e
    simp only [Finset.univ_inter, Digraph.enteringArcs, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, ht, -⟩
      by_contra he
      have he0 : e.val ≠ 0 := fun h => he (Fin.ext h)
      apply ht
      rw [mem_cut]; left; simp [G, tl, he0]
    · rintro rfl
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [mem_cut]; push Not
        refine ⟨by simp [G, tl], fun j _ => by simp [G, tl]⟩
      · rw [mem_cut]; left; simp [G, hd]

lemma cut_inj (k : ℕ) : Function.Injective (cut k) := by
  intro A B h
  ext j
  have := mem_cut k A ⟨j.val + 2, by omega⟩
  have h2 := mem_cut k B ⟨j.val + 2, by omega⟩
  rw [h] at this
  constructor
  · intro hj
    obtain h3 | ⟨i, hi, hij⟩ := h2.1 (this.2 (Or.inr ⟨j, hj, rfl⟩))
    · simp at h3
    · have : i = j := Fin.ext (by simp at hij; omega)
      rw [← this]; exact hi
  · intro hj
    obtain h3 | ⟨i, hi, hij⟩ := (mem_cut k A ⟨j.val + 2, by omega⟩).1
      (h ▸ (mem_cut k B ⟨j.val + 2, by omega⟩).2 (Or.inr ⟨j, hj, rfl⟩))
    · simp at h3
    · have : i = j := Fin.ext (by simp at hij; omega)
      rw [← this]; exact hi

end EMC

open EMC in
theorem solution (k : ℕ) :
    ∃ G : DirectedGlobalMincut.Sampling.Graph (k + 2) (k + 1),
      (∀ S, IsRootedCut 0 S → 1 ≤ (G.enteringArcs S).card) ∧
      2 ^ k ≤ (Finset.univ.filter (fun S : Finset (Fin (k + 2)) =>
        IsRootedCut 0 S ∧ (G.enteringArcs S).card = 1)).card := by
  refine ⟨EMC.G k, fun S hS => (tree_enters (EMC.G k) 0 Finset.univ (isTree k) S hS).trans
    (Finset.card_le_card Finset.inter_subset_right), ?_⟩
  calc 2 ^ k = (Finset.univ : Finset (Finset (Fin k))).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card_of_injOn (cut k)
      · intro A _
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
        obtain ⟨h1, h2⟩ := respects k A
        refine ⟨h1, ?_⟩
        unfold OneRespects at h2
        rwa [Finset.univ_inter] at h2
      · intro A _ B _ h; exact cut_inj k h
