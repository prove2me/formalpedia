-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Cond.conditioning_one_oracle_call
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:14.395146+00:00
-- url     : https://prove2.me/submissions/8d4771af-3615-48c3-8001-069c53873bee

import Theorems.hex_98.hex_c3.Thm_ChenCapacityTerminals_Exact_flowCutAnswer_optimal

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

/-- cut of the test network for a sink side containing the supersink -/
theorem cot_cut (G : Network) (hV : G.Valid) (r z : ℕ) (hz : z ∉ G.vertices) (b : ℕ → ℕ) (η : ℝ)
    (Y : Finset ℕ) (hzY : z ∈ Y) :
    cut ⟨insert z G.vertices, G.arcs ++ (G.vertices \ {r}).toList.map
        fun v => (⟨v, z, η * b v⟩ : Arc)⟩ Y =
      cut G (Y.erase z) + η * (mass b ((G.vertices \ {r}) \ Y) : ℝ) := by
  unfold cut weight
  rw [List.map_append, List.sum_append]
  congr 1
  · congr 1
    apply List.map_congr_left
    intro e he
    have ht := (hV e he).1
    have hh := (hV e he).2.1
    have htz : e.tail ≠ z := fun h => hz (h ▸ ht)
    have hhz : e.head ≠ z := fun h => hz (h ▸ hh)
    simp only [mem_sdiff, mem_insert, mem_erase]
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨⟨ht, fun h => h1 h.2⟩, hhz, h2⟩
    · rintro ⟨⟨-, h1⟩, -, h2⟩; exact ⟨⟨Or.inr ht, fun h => h1 ⟨htz, h⟩⟩, h2⟩
  · simp only [List.map_map]
    rw [show ((G.vertices \ {r}).toList.map ((fun e : Arc =>
        if e.tail ∈ insert z G.vertices \ Y ∧ e.head ∈ Y then e.capacity else 0) ∘
          fun v => (⟨v, z, η * b v⟩ : Arc))) =
        ((G.vertices \ {r}).toList.map fun v => if v ∉ Y then η * (b v : ℝ) else 0) from by
      apply List.map_congr_left
      intro v hv
      have hvV : v ∈ G.vertices := (mem_sdiff.1 (mem_toList.1 hv)).1
      simp only [Function.comp_apply, mem_sdiff, mem_insert, hzY, and_true]
      by_cases hvY : v ∈ Y
      · simp [hvY]
      · simp [hvY, hvV]]
    rw [Finset.sum_map_toList]
    unfold mass
    push_cast
    rw [mul_sum, ← sum_filter]
    congr 1
    ext v
    simp only [mem_filter, mem_sdiff]

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O)
    (G : Network) (hV : G.Valid) (r : ℕ) (hr : r ∈ G.vertices) (z : ℕ) (hz : z ∉ G.vertices)
    (b : ℕ → ℕ) (η : ℝ) (hη : 0 ≤ η) :
    -- attach a supersink z and an arc v → z of capacity η b(v) from each nonroot v
    let T : Network := ⟨insert z G.vertices, G.arcs ++ (G.vertices \ {r}).toList.map
        fun v => (⟨v, z, η * b v⟩ : Arc)⟩
    -- one oracle call from the root to z ...
    let X : Finset ℕ := (O ⟨T, r, z⟩).shore
    -- ... saturates all added arcs (its cut reaches their total capacity) iff G is conditioned
    (⟨T, r, z⟩ : ExactQuery).Valid ∧
    cut T X ≤ η * (mass b (G.vertices \ {r}) : ℝ) ∧
    (Conditioned G r b η ↔ η * (mass b (G.vertices \ {r}) : ℝ) ≤ cut T X) := by
  intro T X
  have hTV : T.Valid := by
    intro e he
    simp only [T, List.mem_append, List.mem_map, mem_toList] at he
    rcases he with he | ⟨v, hv, rfl⟩
    · exact ⟨mem_insert_of_mem (hV e he).1, mem_insert_of_mem (hV e he).2.1, (hV e he).2.2⟩
    · exact ⟨mem_insert_of_mem (mem_sdiff.1 hv).1, mem_insert_self _ _,
        mul_nonneg hη (Nat.cast_nonneg _)⟩
  have hQ : (⟨T, r, z⟩ : ExactQuery).Valid :=
    ⟨hTV, mem_insert_of_mem hr, mem_insert_self _ _, fun h => hz (by simp only at h; exact h ▸ hr)⟩
  have hopt : OptimalPair T r z X := flowCutAnswer_optimal T r z _ _ (hO _ hQ).2
  set N := G.vertices \ {r} with hN
  -- every sink side Y of T: cut T Y = f(Y \ z) + η b(N \ Y)
  have hcutT : ∀ Y, z ∈ Y → cut T Y = cut G (Y.erase z) + η * (mass b (N \ Y) : ℝ) :=
    fun Y hzY => cot_cut G hV r z hz b η Y hzY
  -- the side {z} costs exactly η b(N)
  have hz1 : PairSide T r z {z} :=
    ⟨⟨singleton_subset_iff.2 (mem_insert_self _ _), singleton_nonempty z,
      fun h => hz (by rw [mem_singleton] at h; exact h ▸ hr)⟩, mem_singleton_self z⟩
  have hcz : cut T {z} = η * (mass b N : ℝ) := by
    rw [hcutT {z} (mem_singleton_self z), erase_singleton]
    have : cut G ∅ = 0 := by simp [cut, weight]
    rw [this, zero_add]
    congr 3
    ext v; simp only [mem_sdiff, mem_singleton]
    constructor
    · rintro ⟨h, -⟩; exact h
    · intro h; exact ⟨h, fun hvz => hz (hvz ▸ (mem_sdiff.1 h).1)⟩
  have hmass : ∀ W ⊆ N, (mass b N : ℝ) = mass b W + mass b (N \ W) := by
    intro W hW
    unfold mass
    push_cast
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hW]
  refine ⟨hQ, hcz ▸ hopt.2 {z} hz1, ?_⟩
  constructor
  · intro hcond
    have hXz := hopt.1.2
    rw [hcutT X hXz]
    have hXN : X.erase z ⊆ N := by
      intro v hv
      obtain ⟨hvz, hvX⟩ := mem_erase.1 hv
      have := hopt.1.1.1 hvX
      rcases mem_insert.1 this with h | h
      · exact absurd h hvz
      · exact mem_sdiff.2 ⟨h, fun h' => hopt.1.1.2.2 (by rw [mem_singleton] at h'; exact h' ▸ hvX)⟩
    have h1 := hcond _ hXN
    have hNX : N \ X = N \ X.erase z := by
      ext v; simp only [mem_sdiff, mem_erase]
      constructor
      · rintro ⟨h, h'⟩; exact ⟨h, fun h'' => h' h''.2⟩
      · rintro ⟨h, h'⟩; exact ⟨h, fun h'' => h' ⟨fun hvz => hz (hvz ▸ (mem_sdiff.1 h).1), h''⟩⟩
    rw [hNX, hmass _ hXN, mul_add]
    linarith
  · intro hge W hW
    have hzW : z ∉ W := fun h => hz (mem_sdiff.1 (hW h)).1
    have hside : PairSide T r z (insert z W) :=
      ⟨⟨insert_subset_insert _ (hW.trans sdiff_subset), insert_nonempty _ _,
        fun h => by
          rcases mem_insert.1 h with h | h
          · exact hz (h ▸ hr)
          · exact (mem_sdiff.1 (hW h)).2 (mem_singleton_self r)⟩, mem_insert_self _ _⟩
    have h1 := le_trans hge (hopt.2 _ hside)
    rw [hcutT _ (mem_insert_self _ _), erase_insert hzW] at h1
    have hNW : N \ insert z W = N \ W := by
      ext v; simp only [mem_sdiff, mem_insert, not_or]
      constructor
      · rintro ⟨h, -, h'⟩; exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩; exact ⟨h, fun hvz => hz (hvz ▸ (mem_sdiff.1 h).1), h'⟩
    rw [hNW, hmass W hW, mul_add] at h1
    linarith
