-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.free_page_endpoints
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:47:13.809396+00:00
-- url     : https://prove2.me/submissions/62c6059c-17ff-406f-86b3-97d05700c5e1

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
import Definitions.hex_70.hex_54.Def_TuzaBelowEightThirds_TuzaSection56
import Theorems.hex_ce.hex_0d.Thm_TuzaBelowEightThirds_TuzaEndToEnd_exists_lexTriple
import Theorems.hex_46.hex_52.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_exists_rep_priv
import Theorems.hex_ce.hex_c0.Thm_TuzaBelowEightThirds_TuzaEndToEnd_lex_covers_and_strict
import Theorems.hex_87.hex_78.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_switching_bound
import Theorems.hex_05.hex_7e.Thm_TuzaBelowEightThirds_TuzaEndToEnd_tuza_baseline_eight_thirds
import Theorems.hex_a8.hex_4e.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_free_page_witness

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem solution
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnu : 1 ≤ nu G) :
    ∃ J : SimpleGraph V, ∃ d : DecidableRel J.Adj, letI := d;
      531 * tau G + 20 + 6 * nu J ≤ 1415 * nu G + 3 * tau J ∧
      2784 * tau G + 105 + 39 * nu J ≤ 7420 * nu G + 12 * tau J := by
  obtain ⟨lt⟩ := exists_lexTriple G
  obtain ⟨R_rep, hRep_sub, hRep_card, hRep_hinge_inj⟩ :=
    sec56_exists_rep_priv lt
  obtain ⟨z, _, _, _, hL, _, _, hb, hlam_safe, _,
      hvT_ex, hstrict_fn⟩ :=
    lex_covers_and_strict lt R_rep hRep_sub hRep_card hRep_hinge_inj
  have hcol := hstrict_fn (by rwa [lt.O_card_eq_nu])
    (by rw [lt.O_card_eq_nu]
        exact tuza_baseline_eight_thirds G)
  unfold Tuza.Counts.Strict at hcol
  have hcol_slack := Int.add_one_le_of_lt hcol
  obtain ⟨_, hsw_raw⟩ :=
    sec56_switching_bound lt R_rep hRep_sub hRep_card hRep_hinge_inj
  have hsw :
      2 * (z.b + z.lam_safe) ≤
        (lexCounts lt R_rep).V + z.v_T_ex +
        (lexCounts lt R_rep).j +
        5 * (lexCounts lt R_rep).B -
        5 * (lexCounts lt R_rep).eta := by
    rw [hb, hlam_safe, hvT_ex]
    exact hsw_raw
  let J := reducedFreePageGraph lt
  obtain ⟨F, _, _, hF, _, hf, hj⟩ :=
    sec56_free_page_witness lt R_rep
  have hj' :
      (lexCounts lt R_rep).tau + (lexCounts lt R_rep).p ≤
      3 * ((lexCounts lt R_rep).a + (lexCounts lt R_rep).m) +
      2 * z.L + (tau J : ℤ) := by
    rw [hL]
    dsimp only [lexCounts, J]
    exact_mod_cast hj
  have hf' :
      z.L + (nu J : ℤ) ≤
      (lexCounts lt R_rep).u + 2 * (lexCounts lt R_rep).j +
      2 * (lexCounts lt R_rep).B -
      5 * (lexCounts lt R_rep).eta := by
    rw [hF, Nat.cast_add] at hf
    rw [hL]
    exact hf
  refine ⟨J, inferInstance, ?_⟩
  have hlast :
      531 * (lexCounts lt R_rep).tau + 20 + 6 * (nu J : ℤ) ≤
        1415 * (lexCounts lt R_rep).k + 3 * (tau J : ℤ) ∧
      2784 * (lexCounts lt R_rep).tau + 105 + 39 * (nu J : ℤ) ≤
        7420 * (lexCounts lt R_rep).k + 12 * (tau J : ℤ) := by
    generalize lexCounts lt R_rep = c at *
    have he := z.deficit
    unfold Tuza.Counts.B Tuza.Counts.V Tuza.Counts.t
      Tuza.Counts.d Tuza.Counts.eta at *
    constructor <;> linarith only [
      hcol_slack, hsw, hf', hj', he, z.contact_cost,
      z.boundary_cost, z.regional, z.residual, z.pages,
      z.hinges, z.private_links, z.matching,
      z.set_aside_links, z.set_aside_groups, z.root_pages,
      z.groups24, z.groups3, z.extra_toggled, z.y_eq, z.L_eq]
  dsimp only [lexCounts] at hlast
  rw [lt.O_card_eq_nu] at hlast
  exact_mod_cast hlast
