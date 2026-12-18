-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.tuza_bootstrapped_below_eight_thirds
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:52:20.985483+00:00
-- url     : https://prove2.me/submissions/0606cb3d-bb7f-43da-a08c-c4e79e206aaf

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
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Std
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Theorems.hex_aa.hex_b6.Thm_TuzaBelowEightThirds_TuzaEndToEnd_tuza_bootstrapped_cluster_bound

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem solution (G : SimpleGraph V) [DecidableRel G.Adj] :
    1149087 * tau G ≤ 3062375 * nu G := by
  have h := tuza_bootstrapped_cluster_bound G
  omega
