-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.sec56_free_page_bounds
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:45:42.291493+00:00
-- url     : https://prove2.me/submissions/8e7d0316-caec-4605-8884-e6c77139caff

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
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
import Definitions.hex_c7.hex_0a.Def_TuzaBelowEightThirds_Tuza
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_70.hex_54.Def_TuzaBelowEightThirds_TuzaSection56
import Theorems.hex_be.hex_73.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_free_page_bounds_parametric

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G)
    (R_rep : Finset (Finset V))
    (hJ0 : 3 * tau (reducedFreePageGraph lt) ≤ 8 * nu (reducedFreePageGraph lt)) :
    let c : Tuza.Counts := {
      k := lt.O.card
      tau := tau G
      a := lt.A.card
      p := lt.Q.card
      m := lt.P.card
      u := (touchedPairedRoots lt.O lt.A (Q lt.O lt.P)).card
      v := (R_rep ∩ links lt.O lt.A (Q lt.O lt.P)).card
      j := (H_L lt).card
    }
    ∃ f : ℤ,
      f ≤ c.d + 9 * c.eta - c.a + c.u + 2 * (c.m - c.p) + c.t ∧
      f ≤ c.u + 2 * c.j + 2 * c.B - 5 * c.eta ∧
      3 * (c.tau + c.p) ≤
        9 * (c.a + c.m) + 6 * ((Q_L lt).card : ℤ) + 8 * (f - ((Q_L lt).card : ℤ)) := by
  intro c
  obtain ⟨f, _, hf1, hf2, hres⟩ :=
    sec56_free_page_bounds_parametric lt R_rep (a0 := 3) (b0 := 8) hJ0
  refine ⟨f, hf1, hf2, ?_⟩
  dsimp only [c]
  simp only [Nat.cast_ofNat] at hres
  linarith only [hres]
