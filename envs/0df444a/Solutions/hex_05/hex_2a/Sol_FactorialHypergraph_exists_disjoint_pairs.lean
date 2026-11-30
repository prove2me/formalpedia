-- Prove2me | solution 1 for FactorialHypergraph.exists_disjoint_pairs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:56:24.494985+00:00
-- url     : https://prove2.me/submissions/a120a532-f02e-46f0-8f42-d82d38dd573e

import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion
import Definitions.hex_05.hex_d8.Def_FactorialHypergraph_ConflictGraph
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Definitions.hex_d9.hex_7a.Def_FactorialHypergraph_Transference
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_4c.hex_31.Def_FactorialHypergraph_MainConditional
import Theorems.hex_de.hex_b3.Thm_FactorialHypergraph_card_le_two_of_dvd_fq_lt
import Theorems.hex_eb.hex_39.Thm_FactorialHypergraph_exists_indepSet_card
import Theorems.hex_47.hex_5f.Thm_FactorialHypergraph_indepSet_conflictGraph


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {L : ℕ} (S : Finset ℕ) (q : ℕ → ℕ)
    (hS : ∀ i ∈ S, 2 ≤ i ∧ i + 2 ≤ L ∧ (q i).Prime ∧ q i ∣ fq i ∧ L < q i) (_hL : 5 < L) :
    ∃ I ⊆ S, (S.card : ℝ) ≤ 4 * (I.card : ℝ) ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → q i ≠ q j) ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → i + 2 ≠ j ∧ j + 2 ≠ i) := by
  classical
  set col : {x // x ∈ S} → ℕ := fun v => q v.1 with hcoldef
  set Bs : {x // x ∈ S} → Finset ℕ := fun v => ({v.1, v.1 + 2} : Finset ℕ) with hBsdef
  -- the conflict graph has maximum degree at most `3`
  have hdeg : ∀ v : {x // x ∈ S}, (conflictGraph col Bs).degree v ≤ 3 := by
    intro v
    have hsub : (conflictGraph col Bs).neighborFinset v ⊆
        (Finset.univ.filter (fun w : {x // x ∈ S} => w ≠ v ∧ col w = col v)) ∪
        (Finset.univ.filter (fun w : {x // x ∈ S} => w.1 + 2 = v.1 ∨ v.1 + 2 = w.1)) := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      obtain ⟨hne, hor⟩ := hw
      have hval : v.1 ≠ w.1 := fun h => hne (Subtype.ext h)
      rcases hor with h | ⟨z, hz⟩
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne, h.symm⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        simp only [hBsdef, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
        obtain ⟨h1, h2⟩ := hz
        rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> omega
    -- at most one neighbour of the same colour
    have hc1 : (Finset.univ.filter (fun w : {x // x ∈ S} => w ≠ v ∧ col w = col v)).card ≤ 1 := by
      obtain ⟨hv2, hvL, hvp, hvd, hvq⟩ := hS v.1 v.2
      have hcard2 : (S.filter (fun j => q j = q v.1)).card ≤ 2 := by
        refine card_le_two_of_dvd_fq_lt hvp _ ?_ ?_
        · intro j hj
          rw [Finset.mem_filter] at hj
          obtain ⟨hj2, hjL, _, _, _⟩ := hS j hj.1
          omega
        · intro j hj
          rw [Finset.mem_filter] at hj
          obtain ⟨_, _, _, hjd, _⟩ := hS j hj.1
          rw [← hj.2]
          exact hjd
      have hvmem : v.1 ∈ S.filter (fun j => q j = q v.1) := Finset.mem_filter.mpr ⟨v.2, rfl⟩
      have himg :
          (Finset.univ.filter (fun w : {x // x ∈ S} => w ≠ v ∧ col w = col v)).image Subtype.val
            ⊆ (S.filter (fun j => q j = q v.1)).erase v.1 := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_filter] at hw
        obtain ⟨-, hwv, hwcol⟩ := hw
        refine Finset.mem_erase.mpr ⟨fun h => hwv (Subtype.ext h), ?_⟩
        exact Finset.mem_filter.mpr ⟨w.2, hwcol⟩
      have hcarderase : ((S.filter (fun j => q j = q v.1)).erase v.1).card ≤ 1 := by
        rw [Finset.card_erase_of_mem hvmem]
        omega
      calc (Finset.univ.filter (fun w : {x // x ∈ S} => w ≠ v ∧ col w = col v)).card
          = ((Finset.univ.filter
              (fun w : {x // x ∈ S} => w ≠ v ∧ col w = col v)).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ ((S.filter (fun j => q j = q v.1)).erase v.1).card := Finset.card_le_card himg
        _ ≤ 1 := hcarderase
    -- at most two neighbours whose designated pair overlaps
    have hc2 : (Finset.univ.filter
        (fun w : {x // x ∈ S} => w.1 + 2 = v.1 ∨ v.1 + 2 = w.1)).card ≤ 2 := by
      have himg : (Finset.univ.filter
          (fun w : {x // x ∈ S} => w.1 + 2 = v.1 ∨ v.1 + 2 = w.1)).image Subtype.val
            ⊆ ({v.1 - 2, v.1 + 2} : Finset ℕ) := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_filter] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hw.2 with h | h <;> omega
      calc (Finset.univ.filter (fun w : {x // x ∈ S} => w.1 + 2 = v.1 ∨ v.1 + 2 = w.1)).card
          = ((Finset.univ.filter
              (fun w : {x // x ∈ S} => w.1 + 2 = v.1 ∨ v.1 + 2 = w.1)).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ ({v.1 - 2, v.1 + 2} : Finset ℕ).card := Finset.card_le_card himg
        _ ≤ 2 := Finset.card_insert_le _ _ |>.trans (by simp)
    have := Finset.card_le_card hsub
    have hunion := Finset.card_union_le
      (Finset.univ.filter (fun w : {x // x ∈ S} => w ≠ v ∧ col w = col v))
      (Finset.univ.filter (fun w : {x // x ∈ S} => w.1 + 2 = v.1 ∨ v.1 + 2 = w.1))
    unfold SimpleGraph.degree
    omega
  obtain ⟨s, hs, hcard⟩ := exists_indepSet_card (conflictGraph col Bs) 3 hdeg
  obtain ⟨hcolne, hBdisj⟩ := indepSet_conflictGraph col Bs s hs
  refine ⟨s.image Subtype.val, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hx
    exact w.2
  · have himgcard : (s.image Subtype.val).card = s.card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hFin : (Fintype.card {x // x ∈ S} : ℝ) = (S.card : ℝ) := by
      simp [Fintype.card_coe]
    rw [himgcard]
    rw [hFin] at hcard
    push_cast at hcard ⊢
    linarith
  · intro i hi j hj hij
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hj
    exact hcolne v hv w hw (fun h => hij (congrArg Subtype.val h))
  · intro i hi j hj hij
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hj
    have hne : v ≠ w := fun h => hij (congrArg Subtype.val h)
    have hd := hBdisj v hv w hw hne
    rw [Finset.disjoint_left] at hd
    constructor
    · intro hcon
      have h1 : (v.1 + 2) ∈ Bs v := by simp [hBsdef]
      have h2 : (v.1 + 2) ∈ Bs w := by
        simp only [hBsdef, Finset.mem_insert, Finset.mem_singleton]; omega
      exact hd h1 h2
    · intro hcon
      have h1 : (v.1 : ℕ) ∈ Bs v := by simp [hBsdef]
      have h2 : (v.1 : ℕ) ∈ Bs w := by
        simp only [hBsdef, Finset.mem_insert, Finset.mem_singleton]; omega
      exact hd h1 h2
end FactorialHypergraph
