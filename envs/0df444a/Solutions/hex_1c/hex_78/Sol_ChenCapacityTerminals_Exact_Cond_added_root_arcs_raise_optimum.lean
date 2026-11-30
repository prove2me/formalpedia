-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Cond.added_root_arcs_raise_optimum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:32:39.617775+00:00
-- url     : https://prove2.me/submissions/3daf5ade-f0a9-45c3-9268-4107b9cc9c50

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (G : Network) (r : ℕ) (extra : List Arc) (ε : ℝ) (hε : 0 < ε) :
    -- appending arcs adds their cut values ...
    (∀ X : Finset ℕ, cut ⟨G.vertices, G.arcs ++ extra⟩ X = cut G X + cut ⟨G.vertices, extra⟩ X) ∧
    -- ... so arcs of nonnegative capacity never decrease a cut ...
    ((∀ e ∈ extra, 0 ≤ e.capacity) → ∀ X : Finset ℕ, cut G X ≤ cut ⟨G.vertices, G.arcs ++ extra⟩ X) ∧
    -- ... and root arcs r → v of capacity ε into every nonroot raise every rooted cut by at least ε,
    -- so they strictly increase the rooted optimum
    (r ∈ G.vertices →
      let G' : Network := ⟨G.vertices, G.arcs ++ (G.vertices.erase r).toList.map fun v => ⟨r, v, ε⟩⟩
      (∀ X, RootSide G r X → cut G X + ε ≤ cut G' X) ∧
      ∀ S S', OptimalRoot G r S → OptimalRoot G' r S' → cut G S + ε ≤ cut G' S') := by
  have happg : ∀ (ex : List Arc) (X : Finset ℕ),
      cut ⟨G.vertices, G.arcs ++ ex⟩ X = cut G X + cut ⟨G.vertices, ex⟩ X := by
    intro ex X
    simp [cut, weight, List.map_append, List.sum_append]
  have happ := happg extra
  refine ⟨happ, ?_, ?_⟩
  · intro hnn X
    rw [happ]
    have : 0 ≤ cut ⟨G.vertices, extra⟩ X := by
      unfold cut weight
      apply List.sum_nonneg
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨e, he, rfl⟩ := hx
      split_ifs
      · exact hnn e he
      · exact le_refl 0
    linarith
  · intro hr G'
    have hroot : ∀ X, RootSide G r X → cut G X + ε ≤ cut G' X := by
      rintro X ⟨hXV, ⟨v, hv⟩, hrX⟩
      have hvr : v ≠ r := fun h => hrX (h ▸ hv)
      show cut G X + ε ≤ cut ⟨G.vertices, G.arcs ++ _⟩ X
      rw [happg]
      have hrV : r ∈ G.vertices \ X := mem_sdiff.2 ⟨hr, hrX⟩
      unfold cut weight
      simp only [List.map_map]
      have hmem : v ∈ (G.vertices.erase r).toList := mem_toList.2 (mem_erase.2 ⟨hvr, hXV hv⟩)
      have hle : ε ≤ ((G.vertices.erase r).toList.map
          ((fun e : Arc => if e.tail ∈ G.vertices \ X ∧ e.head ∈ X then e.capacity else 0) ∘
            fun v => (⟨r, v, ε⟩ : Arc))).sum := by
        have hnn : ∀ x ∈ (G.vertices.erase r).toList.map
            ((fun e : Arc => if e.tail ∈ G.vertices \ X ∧ e.head ∈ X then e.capacity else 0) ∘
              fun v => (⟨r, v, ε⟩ : Arc)), 0 ≤ x := by
          intro x hx
          simp only [List.mem_map, Function.comp_apply] at hx
          obtain ⟨w, -, rfl⟩ := hx
          split_ifs <;> linarith
        have := List.single_le_sum hnn _ (List.mem_map.2 ⟨v, hmem, rfl⟩)
        simpa [Function.comp_apply, hrV, hv, hr, hrX] using this
      linarith
    refine ⟨hroot, fun S S' hS hS' => ?_⟩
    have hS'G : RootSide G r S' := hS'.1
    have h1 := hS.2 S' hS'G
    have h2 := hroot S' hS'G
    linarith
