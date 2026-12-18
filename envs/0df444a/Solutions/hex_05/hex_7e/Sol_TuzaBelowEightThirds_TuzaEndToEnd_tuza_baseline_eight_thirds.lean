-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.tuza_baseline_eight_thirds
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:46:40.433773+00:00
-- url     : https://prove2.me/submissions/36154fc3-ed9a-477d-886c-6924a439e523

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
import Definitions.hex_c7.hex_0a.Def_TuzaBelowEightThirds_Tuza
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1
import Theorems.hex_ce.hex_0d.Thm_TuzaBelowEightThirds_TuzaEndToEnd_exists_lexTriple
import Theorems.hex_46.hex_52.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_exists_rep_priv
import Theorems.hex_ce.hex_c0.Thm_TuzaBelowEightThirds_TuzaEndToEnd_lex_covers_and_strict
import Theorems.hex_87.hex_78.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_switching_bound

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem solution (G : SimpleGraph V) [DecidableRel G.Adj] :
    3 * tau G ≤ 8 * nu G := by
  obtain ⟨lt⟩ := exists_lexTriple G
  obtain ⟨R_rep, hRep_sub, hRep_card, hRep_hinge_inj⟩ := sec56_exists_rep_priv lt
  obtain ⟨z, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    lex_covers_and_strict lt R_rep hRep_sub hRep_card hRep_hinge_inj
  obtain ⟨hB, _⟩ := sec56_switching_bound lt R_rep hRep_sub hRep_card hRep_hinge_inj
  have hbase := Tuza.Counts.baseline (lexCounts lt R_rep) z hB
  dsimp only [lexCounts] at hbase
  rw [lt.O_card_eq_nu] at hbase
  omega
