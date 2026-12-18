-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.two_gate_not_assigned_to_singleton
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:04:11.991715+00:00
-- url     : https://prove2.me/submissions/622f72a3-57c9-4bc6-8a77-c761c652ff97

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
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) {J q₁ q₂ : Finset V} {i₁ i₂ : ℕ}
    (hJ : IsCheckTri lt J) (hcs : checkSources lt J = {q₁, q₂}) (hqne : q₁ ≠ q₂)
    (hi1 : i₁ < (greedyGroups lt).length) (hi2 : i₂ < (greedyGroups lt).length)
    (hq1_in : q₁ ∈ (greedyGroups lt)[i₁].sources)
    (hq2_in : q₂ ∈ (greedyGroups lt)[i₂].sources) :
    2 ≤ ((greedyGroups lt)[min i₁ i₂]'(min_lt_iff.mpr (Or.inl hi1))).sources.card := by
  have hcard2 : (checkSources lt J).card = 2 := by rw [hcs, Finset.card_pair hqne]
  obtain ⟨r₁, r₂, w, _, _, a, b, x, hrne, hcs_r, _, _, _, hwa, _, hwb, _,
      _, _, _, _, _, _, _, _, _, _,
      hr1_eq, hr1_base, _, hr1_verts, _,
      hr2_eq, hr2_base, _, hr2_verts, _,
      hr1_free, hr2_free, _, _, _⟩ := two_gate_contact hJ hcard2
  have hwx_r1 : s(w, x) ∈ singleSides lt r₁ := by
    rw [(singleSides_destruct hwa hr1_eq hr1_base hr1_verts hr1_free).2.1]; simp
  have hwx_r2 : s(w, x) ∈ singleSides lt r₂ := by
    rw [(singleSides_destruct hwb hr2_eq hr2_base hr2_verts hr2_free).2.1]; simp
  have hpair_eq : ({q₁, q₂} : Finset (Finset V)) = {r₁, r₂} := hcs.symm.trans hcs_r
  have hwx_q1 : s(w, x) ∈ singleSides lt q₁ := by
    have hmem : q₁ ∈ ({r₁, r₂} : Finset (Finset V)) := by rw [← hpair_eq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl <;> assumption
  have hwx_q2 : s(w, x) ∈ singleSides lt q₂ := by
    have hmem : q₂ ∈ ({r₁, r₂} : Finset (Finset V)) := by rw [← hpair_eq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl <;> assumption
  let m := min i₁ i₂
  have hm_lt : m < (greedyGroups lt).length := min_lt_iff.mpr (Or.inl hi1)
  have hmem_drop : ∀ (j : ℕ) (hj : j < (greedyGroups lt).length), m ≤ j →
      (greedyGroups lt)[j] ∈ (greedyGroups lt).drop m := by
    intro j hj hmj
    have hidx : j - m < ((greedyGroups lt).drop m).length := by simp; omega
    have hget : ((greedyGroups lt).drop m)[j - m]'hidx = (greedyGroups lt)[j] := by
      simp [Nat.add_sub_of_le hmj]
    rw [← hget]
    exact List.getElem_mem hidx
  have hq1_rem : q₁ ∈ groupUnion ((greedyGroups lt).drop m) :=
    mem_groupUnion_iff.mpr ⟨(greedyGroups lt)[i₁], hmem_drop i₁ hi1 (min_le_left _ _), hq1_in⟩
  have hq2_rem : q₂ ∈ groupUnion ((greedyGroups lt).drop m) :=
    mem_groupUnion_iff.mpr ⟨(greedyGroups lt)[i₂], hmem_drop i₂ hi2 (min_le_right _ _), hq2_in⟩
  have hsub2 : ({q₁, q₂} : Finset (Finset V)) ⊆
      sideSources lt (groupUnion ((greedyGroups lt).drop m)) s(w, x) := by
    intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hq1_rem, hwx_q1⟩
    · exact Finset.mem_filter.mpr ⟨hq2_rem, hwx_q2⟩
  have hle_deg : 2 ≤ sideDeg lt (groupUnion ((greedyGroups lt).drop m)) s(w, x) := by
    have := Finset.card_le_card hsub2
    rwa [Finset.card_pair hqne] at this
  exact hle_deg.trans (greedyGroups_step_degree lt hm_lt s(w, x))
