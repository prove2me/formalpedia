-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.exists_konig_boundary_cover
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:41:38.079905+00:00
-- url     : https://prove2.me/submissions/61f26b3f-6773-4452-86f4-231d3e2a18b8

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_70.hex_74.Def_TuzaBelowEightThirds_TuzaAppendixA_part2
import Theorems.hex_9f.hex_d2.Thm_TuzaBelowEightThirds_TuzaEndToEnd_konig_bipartite

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) :
    ∃ (M : Finset (Finset V × Sym2 V)) (CL : Finset (Finset V)) (CR : Finset (Sym2 V)),
      IsBipMatching (auxBipRel G lt.O lt.A lt.P) M ∧
      (∀ M', IsBipMatching (auxBipRel G lt.O lt.A lt.P) M' → M'.card ≤ M.card) ∧
      IsBipCover (auxBipRel G lt.O lt.A lt.P) CL CR ∧
      CL.card + CR.card = M.card ∧
      CL ⊆ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P) ∧
      (∀ rho ∈ CR, rho ∈ G.edgeFinset ∧ rho ∉ E_init G lt.O lt.A (Q lt.O lt.P)) := by
  classical
  let Rel := auxBipRel G lt.O lt.A lt.P
  obtain ⟨M, hM, hMmax⟩ := exists_max_bipMatching Rel
  obtain ⟨CL0, CR0, hcov0, hcard0⟩ := konig_bipartite Rel M hM hMmax
  let CL := CL0.filter (fun R => ∃ rho, Rel R rho)
  let CR := CR0.filter (fun rho => ∃ R, Rel R rho)
  have hcov : IsBipCover Rel CL CR := by
    intro R rho hRel
    rcases hcov0 R rho hRel with hL | hR
    · exact Or.inl (Finset.mem_filter.mpr ⟨hL, rho, hRel⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hR, R, hRel⟩)
  have hle : CL.card + CR.card ≤ M.card := by
    have h1 : CL.card ≤ CL0.card := Finset.card_le_card (Finset.filter_subset _ CL0)
    have h2 : CR.card ≤ CR0.card := Finset.card_le_card (Finset.filter_subset _ CR0)
    omega
  -- Every vertex cover of Rel has size ≥ M.card (since each p ∈ M is hit by p.1 ∈ CL or p.2 ∈ CR).
  have hge : M.card ≤ CL.card + CR.card := by
    let M1 := M.filter (fun p => p.1 ∈ CL)
    let M2 := M.filter (fun p => p.1 ∉ CL)
    have hMpart : M = M1 ∪ M2 := by
      ext p; simp only [M1, M2, Finset.mem_union, Finset.mem_filter]
      by_cases h : p.1 ∈ CL <;> simp [h]
    have hdisj : Disjoint M1 M2 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have h1le : M1.card ≤ CL.card :=
      Finset.card_le_card_of_injOn Prod.fst
        (fun p hp => (Finset.mem_filter.mp hp).2)
        (fun p hp q hq hEq => hM.2.1 p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hEq)
    have h2le : M2.card ≤ CR.card :=
      Finset.card_le_card_of_injOn Prod.snd
        (fun p hp => by
          have ⟨hpM, hpNotL⟩ := Finset.mem_filter.mp hp
          exact (hcov p.1 p.2 (hM.1 p hpM)).resolve_left hpNotL)
        (fun p hp q hq hEq => hM.2.2 p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hEq)
    rw [hMpart, Finset.card_union_of_disjoint hdisj]
    omega
  have hCL_sub : CL ⊆ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P) := by
    intro R hR
    obtain ⟨rho, hRel⟩ := (Finset.mem_filter.mp hR).2
    exact hRel.1
  have hCR_prop : ∀ rho ∈ CR, rho ∈ G.edgeFinset ∧ rho ∉ E_init G lt.O lt.A (Q lt.O lt.P) := by
    intro rho hrho
    obtain ⟨R, hRel⟩ := (Finset.mem_filter.mp hrho).2
    obtain ⟨T, _, hTb, _, hrhoT, hrhoNot, _⟩ := hRel.2
    exact ⟨triEdges_subset_edgeFinset_of_isNClique hTb.1 hrhoT, hrhoNot⟩
  exact ⟨M, CL, CR, hM, hMmax, hcov, by omega, hCL_sub, hCR_prop⟩
