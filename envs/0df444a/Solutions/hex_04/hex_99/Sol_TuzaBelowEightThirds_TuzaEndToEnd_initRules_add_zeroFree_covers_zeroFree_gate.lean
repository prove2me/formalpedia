-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.initRules_add_zeroFree_covers_zeroFree_gate
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:01:06.890593+00:00
-- url     : https://prove2.me/submissions/ade9376c-b8c2-4b98-a4d3-fdea7f83f641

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

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (lt : LexTriple G) {T : Finset V} {q : Finset V}
    (hq : q ∈ zeroFreePageSources G lt.O lt.A lt.P)
    (hmeet : ¬ Disjoint (triEdges T) (sourceGatesA lt.O q)) (c : V → Bool) :
    ¬ Disjoint (triEdges T)
      (firedEdges (initRules G lt.O lt.A (Q lt.O lt.P) ++ zeroFreePageGateRules G lt.O lt.A lt.P) c) := by
  rw [Finset.not_disjoint_iff] at hmeet
  obtain ⟨g, hgT, hgG⟩ := hmeet
  intro hdisj
  apply Finset.disjoint_left.mp hdisj hgT
  rw [firedEdges_append, Finset.mem_union]
  cases hc : isCross c g
  · left
    have hgEinit : g ∈ E_init G lt.O lt.A (Q lt.O lt.P) :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_inter.mp hgG).2))
    refine mem_firedEdges_iff.mpr ⟨⟨g, fun c => !isCross c g⟩, ?_, by simp [hc], rfl⟩
    rw [initRules, List.mem_append]
    exact Or.inl (List.mem_map.mpr ⟨g, Finset.mem_toList.mpr hgEinit, rfl⟩)
  · right
    refine mem_firedEdges_iff.mpr ⟨⟨g, fun c => isCross c g⟩, ?_, hc, rfl⟩
    rw [zeroFreePageGateRules, List.mem_flatten]
    refine ⟨(sourceGatesA lt.O q).toList.map (fun g' => ⟨g', fun c => isCross c g'⟩),
      List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq, rfl⟩,
      List.mem_map.mpr ⟨g, Finset.mem_toList.mpr hgG, rfl⟩⟩
