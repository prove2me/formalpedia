-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.marked_packing_lemma
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:42:56.439644+00:00
-- url     : https://prove2.me/submissions/5a5e20c8-eef9-4d3d-9df2-5f48f2af95ff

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
import Definitions.hex_c2.hex_d0.Def_TuzaBelowEightThirds_TuzaAppendixC
import Theorems.hex_3e.hex_46.Thm_TuzaBelowEightThirds_TuzaEndToEnd_step2_candidate_cover_or_exchange
import Theorems.hex_db.hex_6f.Thm_TuzaBelowEightThirds_TuzaEndToEnd_step1_multiple_ownership

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section TetrahedronGeometry

variable {V : Type*} [DecidableEq V]


end TetrahedronGeometry


section MarkedPackingDef


end MarkedPackingDef


section OwnershipAndIntersection

variable {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}


end OwnershipAndIntersection


section GeneralExchange

variable {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}


end GeneralExchange


section Step1

variable {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}


end Step1


section Step2

variable {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}


end Step2


section MainTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Marked Packing Lemma (Appendix C, Lemma C.2, existential form):
for every marked packing `(N, M, U)` in a finite simple graph `G₀`, there exist a triangle
cover `E` and a triangle packing `R` in `G₀` such that
`E.card + 9 * mp.N.card + mp.M.card + mp.U.card ≤ 12 * R.card`. -/
theorem marked_packing_lemma_exists (G₀ : SimpleGraph V) [DecidableRel G₀.Adj]
    (mp : MarkedPacking G₀) :
    ∃ (E : Finset (Sym2 V)) (R : Finset (Finset V)),
      IsTriangleCover G₀ E ∧ IsTrianglePacking G₀ R ∧
      E.card + 9 * mp.N.card + mp.M.card + mp.U.card ≤ 12 * R.card := by
  have haux : ∀ d : ℕ, ∀ m : MarkedPacking G₀, nu G₀ - m.N.card = d →
      ∃ (E : Finset (Sym2 V)) (R : Finset (Finset V)),
        IsTriangleCover G₀ E ∧ IsTrianglePacking G₀ R ∧
        E.card + 9 * m.N.card + m.M.card + m.U.card ≤ 12 * R.card := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro m hd
      have hm_le : m.N.card ≤ nu G₀ := card_le_nu m.N_packing
      by_cases hmult : ∃ T ∈ m.N, 2 ≤ markCount m T
      · -- Step 1: multiple ownership exchange (loss <= 7 <= 9)
        obtain ⟨T, hTN, hge2⟩ := hmult
        obtain ⟨m', hN', hloss⟩ := step1_multiple_ownership m hTN hge2
        have hm'_le : m'.N.card ≤ nu G₀ := card_le_nu m'.N_packing
        have hd' : nu G₀ - m'.N.card < d := by omega
        obtain ⟨E, R, hE, hR, hineq⟩ := ih (nu G₀ - m'.N.card) hd' m' rfl
        exact ⟨E, R, hE, hR, by omega⟩
      · -- Step 2: every packing triangle owns at most 1 mark
        push Not at hmult
        have hle1 : ∀ T ∈ m.N, markCount m T ≤ 1 := fun T hT => by
          have := hmult T hT; omega
        rcases step2_candidate_cover_or_exchange m hle1 with
          ⟨E, hEcov, hEcard⟩ | ⟨m', hN', hloss⟩
        · exact ⟨E, m.N, hEcov, m.N_packing, by omega⟩
        · have hm'_le : m'.N.card ≤ nu G₀ := card_le_nu m'.N_packing
          have hd' : nu G₀ - m'.N.card < d := by omega
          obtain ⟨E, R, hE, hR, hineq⟩ := ih (nu G₀ - m'.N.card) hd' m' rfl
          exact ⟨E, R, hE, hR, by omega⟩
  exact haux (nu G₀ - mp.N.card) mp rfl


end MainTheorems

end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem solution (G₀ : SimpleGraph V) [DecidableRel G₀.Adj]
    (mp : MarkedPacking G₀) :
    tau G₀ + 9 * mp.N.card + mp.M.card + mp.U.card ≤ 12 * nu G₀ := by
  obtain ⟨E, R, hE, hR, hineq⟩ := marked_packing_lemma_exists G₀ mp
  have htau : tau G₀ ≤ E.card := tau_le_card hE
  have hnu : R.card ≤ nu G₀ := card_le_nu hR
  omega
