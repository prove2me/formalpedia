-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.tuza_bootstrapped_strictly_dominates_4949
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:52:59.845965+00:00
-- url     : https://prove2.me/submissions/8a06fecc-fe16-409a-be8e-bafc90bc8bd5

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
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Theorems.hex_de.hex_49.Thm_TuzaBelowEightThirds_TuzaEndToEnd_one_le_nu_compGraph
import Theorems.hex_dd.hex_96.Thm_TuzaBelowEightThirds_TuzaEndToEnd_nu_eq_sum_compGraph
import Theorems.hex_eb.hex_cc.Thm_TuzaBelowEightThirds_TuzaEndToEnd_tuza_bootstrapped_rational_bound

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem solution (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((3062375 / 1149087 : ℚ) * (nu G : ℚ) - (43315 / 1149087 : ℚ) * (cDelta G : ℚ) ≤
      (4949 / 1857 : ℚ) * (nu G : ℚ) - (70 / 1857 : ℚ) * (cDelta G : ℚ)) ∧
    (1 ≤ nu G →
      (tau G : ℚ) ≤
        (3062375 / 1149087 : ℚ) * (nu G : ℚ) - (43315 / 1149087 : ℚ) * (cDelta G : ℚ) ∧
      (3062375 / 1149087 : ℚ) * (nu G : ℚ) - (43315 / 1149087 : ℚ) * (cDelta G : ℚ) <
        (4949 / 1857 : ℚ) * (nu G : ℚ) - (70 / 1857 : ℚ) * (cDelta G : ℚ)) := by
  have hcDelta_le_nu : cDelta G ≤ nu G := by
    rw [cDelta, nu_eq_sum_compGraph G]
    calc
      Fintype.card (triInterGraph G).ConnectedComponent
          = ∑ _C : (triInterGraph G).ConnectedComponent, 1 := by simp
      _ ≤ ∑ C : (triInterGraph G).ConnectedComponent, nu (compGraph G C) :=
        Finset.sum_le_sum (fun C _ => one_le_nu_compGraph G C)
  have hcDelta_le_nu_q : (cDelta G : ℚ) ≤ (nu G : ℚ) := by exact_mod_cast hcDelta_le_nu
  have hnu_nonneg : (0 : ℚ) ≤ (nu G : ℚ) := Nat.cast_nonneg _
  have hboot_q := (tuza_bootstrapped_rational_bound G).1
  constructor
  · linarith
  · intro hnu
    have hnu_pos : (1 : ℚ) ≤ (nu G : ℚ) := by exact_mod_cast hnu
    constructor <;> linarith
