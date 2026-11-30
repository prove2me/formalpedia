-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Sched.global_min_all_terminals
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:00:48.097823+00:00
-- url     : https://prove2.me/submissions/4b2443eb-d53a-47ea-8e5e-2a4441b939bd

import Theorems.hex_98.hex_c3.Thm_ChenCapacityTerminals_Exact_flowCutAnswer_optimal
import Theorems.hex_dc.hex_e7.Thm_ChenCapacityTerminals_Exact_reverse_cut_complement

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O)
    (G : Network) (hV : G.Valid) (r : ℕ) (hr : r ∈ G.vertices) (hn : (G.vertices.erase r).Nonempty) :
    -- candidates: the shores of r-to-t queries in G, and the complements of the shores of
    -- r-to-t queries in the reversal, over all nonroots t
    let cands : Finset (Finset ℕ) :=
      (G.vertices.erase r).image (fun t => (O ⟨G, r, t⟩).shore) ∪
      (G.vertices.erase r).image (fun t => G.vertices \ (O ⟨reverseNetwork G, r, t⟩).shore)
    -- a cheapest candidate exists, and every cheapest candidate is a global minimum cut
    (∃ X ∈ cands, ∀ Y ∈ cands, cut G X ≤ cut G Y) ∧
    ∀ X ∈ cands, (∀ Y ∈ cands, cut G X ≤ cut G Y) → OptimalGlobal G X := by
  intro cands
  have hrevV : (reverseNetwork G).Valid := by
    intro e he
    simp only [reverseNetwork, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact ⟨(hV e' he').2.1, (hV e' he').1, (hV e' he').2.2⟩
  -- the oracle answers in both orientations
  have hfw : ∀ t ∈ G.vertices.erase r, OptimalPair G r t (O ⟨G, r, t⟩).shore := by
    intro t ht
    have hQ : (⟨G, r, t⟩ : ExactQuery).Valid :=
      ⟨hV, hr, mem_of_mem_erase ht, fun h => ne_of_mem_erase ht h.symm⟩
    exact flowCutAnswer_optimal G r t _ _ (hO _ hQ).2
  have hbw : ∀ t ∈ G.vertices.erase r,
      OptimalPair (reverseNetwork G) r t (O ⟨reverseNetwork G, r, t⟩).shore := by
    intro t ht
    have hQ : (⟨reverseNetwork G, r, t⟩ : ExactQuery).Valid :=
      ⟨hrevV, hr, mem_of_mem_erase ht, fun h => ne_of_mem_erase ht h.symm⟩
    exact flowCutAnswer_optimal _ r t _ _ (hO _ hQ).2
  -- every candidate is a proper nonempty side
  have hglob : ∀ X ∈ cands, GlobalSide G X := by
    intro X hX
    rcases mem_union.mp hX with h | h
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp h
      obtain ⟨⟨⟨hsub, hne, hrX⟩, -⟩, -⟩ := hfw t ht
      exact ⟨hsub, hne, fun h => hrX (h ▸ hr)⟩
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp h
      obtain ⟨⟨⟨-, -, hrY⟩, htY⟩, -⟩ := hbw t ht
      refine ⟨sdiff_subset, ⟨r, mem_sdiff.mpr ⟨hr, hrY⟩⟩, fun h => ?_⟩
      have : t ∈ G.vertices \ (O ⟨reverseNetwork G, r, t⟩).shore := by
        rw [h]; exact mem_of_mem_erase ht
      exact (mem_sdiff.mp this).2 htY
  -- every proper nonempty side Y is dominated by a candidate
  have hdom : ∀ Y, GlobalSide G Y → ∃ X ∈ cands, cut G X ≤ cut G Y := by
    rintro Y ⟨hYV, hYne, hYne'⟩
    by_cases hrY : r ∈ Y
    · -- the complement avoids r and is a sink side in the reversal
      obtain ⟨t, htV, htY⟩ : ∃ t ∈ G.vertices, t ∉ Y := by
        by_contra hcon
        exact hYne' (Subset.antisymm hYV (fun x hx => by
          by_contra hxY; exact hcon ⟨x, hx, hxY⟩))
      have ht : t ∈ G.vertices.erase r := mem_erase.mpr ⟨fun h => htY (h ▸ hrY), htV⟩
      refine ⟨G.vertices \ (O ⟨reverseNetwork G, r, t⟩).shore,
        mem_union_right _ (mem_image.mpr ⟨t, ht, rfl⟩), ?_⟩
      have hside : PairSide (reverseNetwork G) r t (G.vertices \ Y) :=
        ⟨⟨sdiff_subset, ⟨t, mem_sdiff.mpr ⟨htV, htY⟩⟩, fun h => (mem_sdiff.mp h).2 hrY⟩,
          mem_sdiff.mpr ⟨htV, htY⟩⟩
      have h1 := (hbw t ht).2 _ hside
      rw [reverse_cut_complement G hV, reverse_cut_complement G hV,
        Finset.sdiff_sdiff_eq_self hYV] at h1
      exact h1
    · obtain ⟨t, htY⟩ := hYne
      have ht : t ∈ G.vertices.erase r := mem_erase.mpr ⟨fun h => hrY (h ▸ htY), hYV htY⟩
      exact ⟨_, mem_union_left _ (mem_image.mpr ⟨t, ht, rfl⟩),
        (hfw t ht).2 Y ⟨⟨hYV, ⟨t, htY⟩, hrY⟩, htY⟩⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨t, ht⟩ := hn
    have hne : cands.Nonempty := ⟨_, mem_union_left _ (mem_image.mpr ⟨t, ht, rfl⟩)⟩
    obtain ⟨X, hX, hmin⟩ := cands.exists_min_image (cut G) hne
    exact ⟨X, hX, hmin⟩
  · intro X hX hmin
    refine ⟨hglob X hX, fun Y hY => ?_⟩
    obtain ⟨Z, hZ, hZY⟩ := hdom Y hY
    exact le_trans (hmin Z hZ) hZY
