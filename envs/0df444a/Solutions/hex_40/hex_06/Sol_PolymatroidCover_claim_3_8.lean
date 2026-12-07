-- Prove2me | solution 1 for PolymatroidCover.claim_3_8
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T12:27:01.817525+00:00
-- url     : https://prove2.me/submissions/c0cadc0e-2420-48ef-a706-01b9eabead6a

import Mathlib
import Definitions.hex_13.hex_d6.Def_PolymatroidCover_IsPolymatroid
import Definitions.hex_31.hex_71.Def_PolymatroidCover_IsValidColoring
import Definitions.hex_8d.hex_34.Def_PolymatroidCover_IsValidSeq

open PolymatroidCover

theorem pc38_mem_foldr {n : ℕ} (l : List (Finset (Fin n))) (a : Fin n) :
    a ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, a ∈ s := by
  induction l with
  | nil => simp
  | cons s l ih => simp [ih]

theorem pc38_mem_blockSet {n k : ℕ} (T : List (Layer n k)) (j : Fin k) (x : Layer n k)
    (hx : x ∈ T) (hc : x.color = j) (a : Fin n) (ha : a ∈ x.block) : a ∈ blockSet T j := by
  unfold blockSet
  rw [pc38_mem_foldr]
  exact ⟨x.block, List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by simp [hc]⟩, rfl⟩, ha⟩

theorem pc38_addSet_snoc {n k : ℕ} (L : List (Layer n k)) (x : Layer n k) (j : Fin k) :
    addSet (L ++ [x]) j = if x.color = j then insert x.add (addSet L j) else addSet L j := by
  unfold addSet
  by_cases hc : x.color = j
  · ext y; simp [List.filter_append, hc]
  · simp [List.filter_append, hc]

theorem solution {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f) (hloop : ∀ e : Fin n, 0 < f {e})
    (S : Finset (Fin n)) (col : Fin k → Finset (Fin n)) (hcol : IsValidColoring f S col)
    (h : Fin n) (hh : h ∉ S)
    (T : List (Layer n k)) (hT : IsValidSeq f h col T)
    (a : Fin n) (j : Fin k) (hpair : IsAddingPair f h T a j) (hR : IsBlockingSet f col T a j ∅)
    (hah : a ≠ h) (i' : ℕ) (hi' : i' < T.length) (ha : a ∈ (T[i']'hi').block) :
    ∀ (t : ℕ) (ht : t < i'), (T[t]'(ht.trans hi')).color = (T[i']'hi').color →
      IsMinimalMinimizer
        (fun X => deficCond f X
          (addSet (T.take (t + 1)) (T[i']'hi').color ∪ blockSet (T.take t) (T[i']'hi').color))
        ((col (T[i']'hi').color).erase a \ blockSet (T.take t) (T[i']'hi').color)
        (T[t]'(ht.trans hi')).block := by
  intro t ht hc
  have htl : t < T.length := ht.trans hi'
  obtain ⟨-, ⟨hRD, hRmin, hRminl⟩, -⟩ := hT t htl
  obtain ⟨-, ⟨hD', -, -⟩, -⟩ := hT i' hi'
  rw [hc] at hRD hRmin hRminl
  -- a is not in T[t].block: T[t].block ⊆ B^{<i'} while T[i'].block avoids it
  have hat : a ∉ (T[t]'htl).block := by
    intro hmem
    have h1 : a ∈ blockSet (T.take i') (T[i']'hi').color :=
      pc38_mem_blockSet _ _ (T[t]'htl)
        (by rw [List.mem_iff_getElem]; exact ⟨t, by simp; omega, by simp⟩) hc a hmem
    exact (Finset.mem_sdiff.1 (hD' ha)).2 h1
  have hset : addSet (T.take (t + 1)) (T[i']'hi').color ∪ blockSet (T.take t) (T[i']'hi').color
      = insert (T[t]'htl).add (addSet (T.take t) (T[i']'hi').color ∪
          blockSet (T.take t) (T[i']'hi').color) := by
    rw [List.take_add_one, List.getElem?_eq_getElem htl, Option.toList_some, pc38_addSet_snoc,
      if_pos hc, Finset.insert_union]
  simp only [hset]
  have hsub : (col (T[i']'hi').color).erase a \ blockSet (T.take t) (T[i']'hi').color ⊆
      col (T[i']'hi').color \ blockSet (T.take t) (T[i']'hi').color :=
    Finset.sdiff_subset_sdiff (Finset.erase_subset _ _) le_rfl
  refine ⟨?_, fun X hX => hRmin X (hX.trans hsub), hRminl⟩
  intro x hx
  have hx' := hRD hx
  rw [Finset.mem_sdiff] at hx' ⊢
  exact ⟨Finset.mem_erase.2 ⟨fun hxa => hat (hxa ▸ hx), hx'.1⟩, hx'.2⟩
