-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.ruleCount_two_incident_cross
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:06:04.895383+00:00
-- url     : https://prove2.me/submissions/7ac0c49b-7518-43c9-a127-ab9eb42708eb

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
import Theorems.hex_34.hex_80.Thm_TuzaBelowEightThirds_TuzaEndToEnd_pow_mul_card_filter_local

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section TrianglesAndPackings

variable {V : Type*} [DecidableEq V]


end TrianglesAndPackings

section Invariants

variable {V : Type*} [Fintype V] [DecidableEq V]


end Invariants

section ClusterDecomposition

variable {V : Type*} [DecidableEq V]


variable [Fintype V]


end ClusterDecomposition


section LexOptimal

variable {V : Type*} [DecidableEq V]


end LexOptimal


section IndependentDomains

variable {V : Type*} [DecidableEq V]


end IndependentDomains


section ColoringCalculus


/-- Exact weight 2 for two incident crossing edges (`w, u, v` pairwise distinct):
`8 * |{c | c w ≠ c u ∧ c w ≠ c v}| = 2 * 2^|V|`. -/
theorem two_incident_cross_weight {V : Type*} [Fintype V] [DecidableEq V]
    {w u v : V} (hwu : w ≠ u) (hwv : w ≠ v) (huv : u ≠ v) :
    8 * (Finset.univ.filter (fun c : V → Bool => c w ≠ c u ∧ c w ≠ c v)).card =
      2 * 2 ^ Fintype.card V := by
  have h := pow_mul_card_filter_local (emb3 hwu hwv huv)
    (fun g : Fin 3 → Bool => g 0 ≠ g 1 ∧ g 0 ≠ g 2)
  have hcount : (Finset.univ.filter
      (fun g : Fin 3 → Bool => g 0 ≠ g 1 ∧ g 0 ≠ g 2)).card = 2 := by decide
  rw [hcount] at h
  change 2 ^ 3 * (Finset.univ.filter (fun c : V → Bool => c w ≠ c u ∧ c w ≠ c v)).card =
    2 * 2 ^ Fintype.card V at h
  omega


end ColoringCalculus


section KonigBipartite

variable {α β : Type*}


end KonigBipartite

end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (e : Sym2 V) {w u v : V} (hwu : w ≠ u) (hwv : w ≠ v) (huv : u ≠ v) :
    8 * ruleCount ⟨e, fun c => isCross c s(w, u) && isCross c s(w, v)⟩ =
      2 * 2 ^ Fintype.card V := by
  have hfilt : Finset.univ.filter
      (fun c : V → Bool => (isCross c s(w, u) && isCross c s(w, v)) = true) =
      Finset.univ.filter (fun c : V → Bool => c w ≠ c u ∧ c w ≠ c v) := by
    ext c; simp [isCross_mk]
  unfold ruleCount
  rw [hfilt]
  exact two_incident_cross_weight hwu hwv huv
