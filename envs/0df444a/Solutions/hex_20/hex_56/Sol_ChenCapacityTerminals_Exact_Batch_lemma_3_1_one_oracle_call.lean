-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Batch.lemma_3_1_one_oracle_call
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:50:13.78467+00:00
-- url     : https://prove2.me/submissions/7a961017-dfb7-42ce-84f3-b61f327ddff7

import Theorems.hex_44.hex_3f.Thm_ChenCapacityTerminals_Exact_optimal_augmented_projection
import Theorems.hex_87.hex_85.Thm_ChenCapacityTerminals_Exact_enclosure_properties
import Theorems.hex_98.hex_c3.Thm_ChenCapacityTerminals_Exact_flowCutAnswer_optimal

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O)
    (G : Network) (hG : G.Valid) (r : ℕ) (hr : r ∈ G.vertices)
    (J : Finset ℕ) (hJ : J ⊆ G.vertices \ {r}) (U : ℝ) (hU : 0 < U)
    (z : ℕ) (hz : z ∉ G.vertices) (b : ℕ → ℕ) :
    -- one fixed-pair oracle call r → z in the supersink network D + {t → z : t ∈ J} ...
    let B : Finset ℕ := (O ⟨enclosureNetwork G J U z, r, z⟩).shore.erase z
    -- ... is a valid query whose shore, without z, is an enclosure B (Lemma 3.1):
    (⟨enclosureNetwork G J U z, r, z⟩ : ExactQuery).Valid ∧
    Enclosure G r J U B ∧
    -- 1. every t ∈ J \ B has r-to-t minimum-cut value at least U
    (∀ t ∈ J \ B, ∀ X, PairSide G r t X → U ≤ cut G X) ∧
    -- 2. every t ∈ J ∩ B has a minimum r-to-t sink side contained in B
    (∀ t ∈ J ∩ B, ∃ X, OptimalPair G r t X ∧ X ⊆ B) ∧
    -- 3. f(B) ≤ U |J ∩ B|, and b(B) ≤ (U/η) |J ∩ B| when G is conditioned at rate η
    cut G B ≤ U * (J ∩ B).card ∧
    (∀ η : ℝ, 0 < η → Conditioned G r b η → (mass b B : ℝ) ≤ U / η * (J ∩ B).card) := by
  intro B
  have hNV : (enclosureNetwork G J U z).Valid := by
    intro e he
    simp only [enclosureNetwork, List.mem_append, List.mem_map, Finset.mem_toList] at he
    rcases he with he | ⟨t, ht, rfl⟩
    · exact ⟨mem_insert_of_mem (hG e he).1, mem_insert_of_mem (hG e he).2.1, (hG e he).2.2⟩
    · exact ⟨mem_insert_of_mem (mem_sdiff.1 (hJ ht)).1, mem_insert_self _ _, hU.le⟩
  have hQ : (⟨enclosureNetwork G J U z, r, z⟩ : ExactQuery).Valid :=
    ⟨hNV, mem_insert_of_mem hr, mem_insert_self _ _, fun h => hz (by simp only at h; exact h ▸ hr)⟩
  have hopt : OptimalPair (enclosureNetwork G J U z) r z (O ⟨enclosureNetwork G J U z, r, z⟩).shore :=
    flowCutAnswer_optimal _ r z _ _ (hO _ hQ).2
  have hB : Enclosure G r J U B := optimal_augmented_projection G r J U z hG hr hJ hz _ hopt
  obtain ⟨h1, h2, h3, h4⟩ := enclosure_properties G r J U b hG hJ hU B hB
  exact ⟨hQ, hB, h1, h2, h3, h4⟩
