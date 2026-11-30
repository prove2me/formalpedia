-- Prove2me | solution 1 for GroupLabeledMatroid.Proximity.maximum_cost_circuit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:28:44.293614+00:00
-- url     : https://prove2.me/submissions/01048e22-2911-44dd-8a60-a9d62da04b9e

import Definitions.hex_7e.hex_85.Def_GroupLabeledMatroid_Proximity_ContractionFiltration
import Theorems.hex_5e.hex_6b.Thm_GroupLabeledMatroid_Proximity_circuit_base_exchange
open scoped Pointwise
open GroupLabeledMatroid.Proximity

theorem solution {E G : Type*} [Fintype E] [DecidableEq E] [AddCommGroup G] [DecidableEq G]
    (M : Matroid E) (ℓ : E → G) (c : E → ℝ) (A B : Finset E)
    (hblock : IsBlockPair M ℓ c A B) (hpos : 0 < M.eRank.toNat)
    (C : Finset E) (hC : M.IsCircuit (C : Set E)) :
    ∃ e ∈ C ∩ B, ∀ f ∈ C, c f ≤ c e := by
  obtain ⟨hA, _hB, _hdisj, hcover⟩ := hblock
  by_contra hno
  have hne : C.Nonempty := by
    have := hC.nonempty
    exact_mod_cast this
  obtain ⟨a, haC, hamax⟩ := Finset.exists_max_image C c hne
  have haE : a ∈ (A ∪ B : Finset E) := by
    have : (a : E) ∈ M.E := hC.subset_ground (by exact_mod_cast haC)
    rw [← hcover] at this
    exact_mod_cast this
  have haB : a ∉ B := fun haB => hno ⟨a, Finset.mem_inter.2 ⟨haC, haB⟩, hamax⟩
  have haA : a ∈ A := by
    rcases Finset.mem_union.1 haE with h | h
    · exact h
    · exact absurd h haB
  obtain ⟨b, hb, hbase⟩ :=
    circuit_base_exchange M A C hA.1 hC a (Finset.mem_inter.2 ⟨haA, haC⟩)
  rw [Finset.mem_sdiff] at hb
  have hbE : b ∈ (A ∪ B : Finset E) := by
    have : (b : E) ∈ M.E := hC.subset_ground (by exact_mod_cast hb.1)
    rw [← hcover] at this
    exact_mod_cast this
  have hbB : b ∈ B := by
    rcases Finset.mem_union.1 hbE with h | h
    · exact absurd h hb.2
    · exact h
  have hlt : c b < c a := by
    by_contra hge
    push Not at hge
    exact hno ⟨b, Finset.mem_inter.2 ⟨hb.1, hbB⟩, fun f hf => (hamax f hf).trans hge⟩
  have hcost := hA.2 _ hbase
  have hbnot : b ∉ A.erase a := fun h => hb.2 (Finset.mem_of_mem_erase h)
  unfold costSum at hcost
  rw [Finset.sum_insert hbnot, Finset.sum_erase_eq_sub haA] at hcost
  linarith
