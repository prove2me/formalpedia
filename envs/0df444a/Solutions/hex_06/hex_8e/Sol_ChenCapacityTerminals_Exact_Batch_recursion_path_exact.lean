-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Batch.recursion_path_exact
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:13:17.189586+00:00
-- url     : https://prove2.me/submissions/831fe76e-3372-45f1-acaf-9e2b7afc6d95

import Theorems.hex_e5.hex_0c.Thm_ChenCapacityTerminals_Exact_Batch_recursion_step_one_oracle_call

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem rp_dummy (H : Network) : dummy H ∉ H.vertices := by
  intro h
  have := Finset.le_sup (f := id) h
  simp only [dummy, id] at this ⊢
  omega

theorem rp_step (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (r : ℕ)
    (H : Network) (hH : H.Valid) (hr : r ∈ H.vertices) (Jp : Finset ℕ) (U : ℝ) (hU : 0 < U) :
    let J := Jp ∩ (H.vertices \ {r})
    let B := (O ⟨enclosureNetwork H J U (dummy H), r, dummy H⟩).shore.erase (dummy H)
    let R : Network := ⟨insert r B, (H.arcs.filter (fun e => e.head ∈ B)).map
        (fun e => ⟨if e.tail ∈ B then e.tail else r, e.head, e.capacity⟩)⟩
    R.Valid ∧ r ∈ R.vertices ∧ (R.vertices \ {r} ⊆ H.vertices \ {r}) ∧
      ∀ t ∈ Jp, ∀ Y, OptimalPair R r t Y → OptimalPair H r t Y := by
  intro J B R
  have hJ : J ⊆ H.vertices \ {r} := inter_subset_right
  obtain ⟨-, h2, -⟩ := ChenCapacityTerminals.Exact.Batch.recursion_step_one_oracle_call O hO H hH r hr J hJ U hU
    (dummy H) (rp_dummy H)
  -- B lies in V(H) \ {r}: it is the ordinary part of a minimum r-z side of the supersink network
  have hNV : (enclosureNetwork H J U (dummy H)).Valid := by
    intro e he
    simp only [enclosureNetwork, List.mem_append, List.mem_map, Finset.mem_toList] at he
    rcases he with he | ⟨t, ht, rfl⟩
    · exact ⟨mem_insert_of_mem (hH e he).1, mem_insert_of_mem (hH e he).2.1, (hH e he).2.2⟩
    · exact ⟨mem_insert_of_mem (mem_sdiff.1 (hJ ht)).1, mem_insert_self _ _, hU.le⟩
  have hQ : (⟨enclosureNetwork H J U (dummy H), r, dummy H⟩ : ExactQuery).Valid :=
    ⟨hNV, mem_insert_of_mem hr, mem_insert_self _ _,
      fun h => rp_dummy H (by simp only at h; exact h ▸ hr)⟩
  have hFCA := (hO _ hQ).2
  have hBV : B ⊆ H.vertices \ {r} := by
    intro x hx
    obtain ⟨hxz, hxS⟩ := mem_erase.1 hx
    obtain ⟨-, -, -, -, ⟨⟨hSV, -, hrS⟩, -⟩, -⟩ := hFCA
    have hxV := hSV hxS
    simp only [enclosureNetwork, mem_insert] at hxV
    rcases hxV with h | h
    · exact absurd h hxz
    · exact mem_sdiff.2 ⟨h, fun h' => hrS (by rw [mem_singleton] at h'; exact h' ▸ hxS)⟩
  have hrB : r ∉ B := fun h => (mem_sdiff.1 (hBV h)).2 (mem_singleton_self r)
  have hRV : R.Valid := by
    intro e he
    simp only [R, List.mem_map, List.mem_filter] at he
    obtain ⟨e', ⟨he', hh⟩, rfl⟩ := he
    refine ⟨?_, mem_insert_of_mem (by simpa using hh), (hH e' he').2.2⟩
    dsimp only
    split_ifs with h
    · exact mem_insert_of_mem h
    · exact mem_insert_self _ _
  have hsub : R.vertices \ {r} ⊆ H.vertices \ {r} := by
    intro x hx
    obtain ⟨hxR, hxr⟩ := mem_sdiff.1 hx
    rcases mem_insert.1 hxR with h | h
    · exact absurd (mem_singleton.2 h) hxr
    · exact hBV h
  refine ⟨hRV, mem_insert_self _ _, hsub, fun t ht Y hY => ?_⟩
  have htB : t ∈ B := by
    have htY := hY.1.2
    rcases mem_insert.1 (hY.1.1.1 htY) with h | h
    · exact absurd (h ▸ htY) hY.1.1.2.2
    · exact h
  have htJ : t ∈ J ∩ B := mem_inter.2 ⟨mem_inter.2 ⟨ht, hBV htB⟩, htB⟩
  exact h2 t htJ Y hY

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O)
    (G : Network) (hG : G.Valid) (r : ℕ) (hr : r ∈ G.vertices)
    -- a root-to-leaf path of the recursion: at each level a group J and a threshold U > 0
    (steps : List (Finset ℕ × ℝ)) (hU : ∀ p ∈ steps, 0 < p.2) :
    -- one level: find the Lemma 3.1 region B of the active group with one oracle call
    -- (supersink dummy H), then restrict to B, redirecting external tails to the root
    let step : Network → Finset ℕ × ℝ → Network := fun H p =>
      let J := p.1 ∩ (H.vertices \ {r})
      let B := (O ⟨enclosureNetwork H J p.2 (dummy H), r, dummy H⟩).shore.erase (dummy H)
      ⟨insert r B, (H.arcs.filter (fun e => e.head ∈ B)).map
        (fun e => ⟨if e.tail ∈ B then e.tail else r, e.head, e.capacity⟩)⟩
    let Hf : Network := steps.foldl step G
    -- the final region is a valid rooted network inside G ...
    Hf.Valid ∧ r ∈ Hf.vertices ∧ Hf.vertices \ {r} ⊆ G.vertices \ {r} ∧
    -- ... and for a terminal active at every level, a minimum r-t side of the final region
    -- is a minimum r-t side of G: the leaf reports the original pair value
    ∀ t, (∀ p ∈ steps, t ∈ p.1) → ∀ Y, OptimalPair Hf r t Y → OptimalPair G r t Y := by
  intro step Hf
  induction steps generalizing G with
  | nil => exact ⟨hG, hr, subset_rfl, fun t _ Y hY => hY⟩
  | cons p ps ih =>
    obtain ⟨hRV, hrR, hsub, htr⟩ := rp_step O hO r G hG hr p.1 p.2 (hU p (by simp))
    obtain ⟨h1, h2, h3, h4⟩ := ih (step G p) hRV hrR (fun q hq => hU q (by simp [hq]))
    refine ⟨h1, h2, h3.trans hsub, fun t ht Y hY => ?_⟩
    have hYR := h4 t (fun q hq => ht q (by simp [hq])) Y hY
    exact htr t (ht p (by simp)) Y hYR
