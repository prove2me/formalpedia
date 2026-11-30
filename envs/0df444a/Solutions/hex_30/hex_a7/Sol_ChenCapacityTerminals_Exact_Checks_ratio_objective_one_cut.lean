-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Checks.ratio_objective_one_cut
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:55:34.91825+00:00
-- url     : https://prove2.me/submissions/ef69d13f-e2cd-4f26-8c81-b5f40f12d3b7

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (G : Network) (hV : G.Valid) (r z : ℕ) (hz : z ∉ G.vertices) (b : ℕ → ℕ) (p q : ℝ) :
    -- scale every arc by q and add an arc of capacity p b(v) from each nonroot v to a fresh z
    let H : Network := ⟨insert z G.vertices,
      G.arcs.map (fun e => ⟨e.tail, e.head, q * e.capacity⟩) ++
        (G.vertices \ {r}).toList.map fun v => ⟨v, z, p * b v⟩⟩
    -- then each shore Y ∪ {z} costs q f(Y) - p b(Y) plus the constant p b(V \ {r}) ...
    (∀ Y ⊆ G.vertices \ {r}, cut H (insert z Y) =
      q * cut G Y - p * mass b Y + p * mass b (G.vertices \ {r})) ∧
    -- ... so one minimum r--z cut of H, with z removed, minimizes q f(Y) - p b(Y)
    (∀ X, OptimalPair H r z X → X.erase z ⊆ G.vertices \ {r} ∧
      ∀ Y ⊆ G.vertices \ {r}, q * cut G (X.erase z) - p * mass b (X.erase z) ≤
        q * cut G Y - p * mass b Y) := by
  intro H
  have hform : ∀ Y ⊆ G.vertices \ {r}, cut H (insert z Y) =
      q * cut G Y - p * mass b Y + p * mass b (G.vertices \ {r}) := by
    intro Y hY
    have hzY : z ∉ Y := fun h => hz (mem_sdiff.1 (hY h)).1
    unfold cut weight
    simp only [H, List.map_append, List.sum_append, List.map_map]
    have h1 : (G.arcs.map ((fun e : Arc => if e.tail ∈ insert z G.vertices \ insert z Y ∧
          e.head ∈ insert z Y then e.capacity else 0) ∘
          fun e : Arc => (⟨e.tail, e.head, q * e.capacity⟩ : Arc))).sum =
        q * (G.arcs.map fun e => if e.tail ∈ G.vertices \ Y ∧ e.head ∈ Y then e.capacity else 0).sum := by
      rw [← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro e he
      obtain ⟨ht, hh, _⟩ := hV e he
      have htz : e.tail ≠ z := fun h => hz (h ▸ ht)
      have hhz : e.head ≠ z := fun h => hz (h ▸ hh)
      simp only [Function.comp, mem_sdiff, mem_insert, htz, hhz, false_or, ht, true_and]
      split_ifs <;> simp
    have e1 : ∑ v ∈ G.vertices \ {r}, (if v ∈ Y then 0 else p * (b v : ℝ)) =
        ∑ v ∈ (G.vertices \ {r}) \ Y, p * (b v : ℝ) := by
      rw [← Finset.sum_sdiff hY]
      have : ∑ v ∈ Y, (if v ∈ Y then 0 else p * (b v : ℝ)) = 0 :=
        Finset.sum_eq_zero fun v hv => by simp [hv]
      rw [this, add_zero]
      apply Finset.sum_congr rfl
      intro v hv
      simp [(mem_sdiff.1 hv).2]
    have h2 : ((G.vertices \ {r}).toList.map ((fun e : Arc => if e.tail ∈ insert z G.vertices \ insert z Y ∧
          e.head ∈ insert z Y then e.capacity else 0) ∘ fun v => (⟨v, z, p * b v⟩ : Arc))).sum =
        p * ((mass b (G.vertices \ {r}) : ℝ) - mass b Y) := by
      have : ((G.vertices \ {r}).toList.map ((fun e : Arc => if e.tail ∈ insert z G.vertices \ insert z Y ∧
          e.head ∈ insert z Y then e.capacity else 0) ∘ fun v => (⟨v, z, p * b v⟩ : Arc))).sum =
          ∑ v ∈ G.vertices \ {r}, (if v ∈ Y then 0 else p * b v) := by
        rw [Finset.sum_map_toList]
        apply Finset.sum_congr rfl
        intro v hv
        have hvV : v ∈ G.vertices := (mem_sdiff.1 hv).1
        have hvz : v ≠ z := fun h => hz (h ▸ hvV)
        simp only [Function.comp, mem_sdiff, mem_insert, hvz, false_or, hvV, true_and, true_or, and_true]
        split_ifs <;> simp_all
      rw [this, e1]
      unfold mass
      rw [← Finset.sum_sdiff hY (f := b)]
      push_cast
      rw [add_sub_cancel_right, Finset.mul_sum]
    rw [h1, h2]
    ring
  refine ⟨hform, fun X hX => ?_⟩
  obtain ⟨⟨⟨hXV, hXne, hrX⟩, hzX⟩, hopt⟩ := hX
  have hsub : X.erase z ⊆ G.vertices \ {r} := by
    intro v hv
    obtain ⟨hvz, hvX⟩ := mem_erase.1 hv
    have := hXV hvX
    simp only [H, mem_insert] at this
    rcases this with h | h
    · exact absurd h hvz
    · exact mem_sdiff.2 ⟨h, by simp only [mem_singleton]; rintro rfl; exact hrX hvX⟩
  refine ⟨hsub, fun Y hY => ?_⟩
  have hXeq : insert z (X.erase z) = X := insert_erase hzX
  have hside : PairSide H r z (insert z Y) := by
    refine ⟨⟨?_, insert_nonempty _ _, ?_⟩, mem_insert_self _ _⟩
    · intro v hv
      simp only [H, mem_insert] at hv ⊢
      rcases hv with h | h
      · exact Or.inl h
      · exact Or.inr (mem_sdiff.1 (hY h)).1
    · intro h
      rcases mem_insert.1 h with h | h
      · exact hrX (h ▸ hzX)
      · exact (mem_sdiff.1 (hY h)).2 (mem_singleton_self r)
  have := hopt _ hside
  rw [← hXeq, hform _ hsub, hform _ hY] at this
  linarith
