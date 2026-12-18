-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.ruleCount_gate_partners
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:07:21.931049+00:00
-- url     : https://prove2.me/submissions/7fea00cc-e7de-44d2-801b-053a5265c317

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
import Theorems.hex_4b.hex_52.Thm_TuzaBelowEightThirds_TuzaEndToEnd_gate_partners_weight

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (e : Sym2 V) {w u : V} {S : Finset V} (hwS : w ∉ S) (huS : u ∉ S) (hwu : w ≠ u) :
    8 * ruleCount ⟨e, fun c => decide (c w ≠ c u ∧ ∃ v ∈ S, c w ≠ c v)⟩ ≤
      (if S.card = 0 then 0 else if S.card = 1 then 2 else if S.card = 2 then 3 else 4) *
        2 ^ Fintype.card V := by
  have hfilt : Finset.univ.filter
      (fun c : V → Bool => decide (c w ≠ c u ∧ ∃ v ∈ S, c w ≠ c v) = true) =
      Finset.univ.filter (fun c : V → Bool => c w ≠ c u ∧ ∃ v ∈ S, c w ≠ c v) := by
    ext c; simp
  unfold ruleCount
  rw [hfilt]
  exact gate_partners_weight hwS huS hwu
